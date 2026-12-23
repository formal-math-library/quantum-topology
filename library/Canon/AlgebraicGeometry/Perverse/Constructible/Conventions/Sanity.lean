import Canon.AlgebraicGeometry.Perverse.Constructible.Conventions
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.AffinePieces
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.ClosedImmersion
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.SingleDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section

universe w u

open CategoryTheory Limits Set Opposite AlgebraicGeometry MicrolocalSheaf
open ComplementaryLemmas (AlgebraicPieces InfiniteAffine closedConstant)

namespace ConventionsSanity

/-- `2` is prime, so `ZMod 2 = F₂` is a field. -/
instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- In the étale context `H*(Σ, −)` is computed on a scheme over `k̄` (geometric base change).
Catalogue: rt-not-convention-h-singular-de-rham-tale-cohomology-according-cont. -/
theorem etale_cohomologySpace_over_closure {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) :
    Nonempty (SheafContext.etale.cohomologySpace s ⟶
      Spec (CommRingCat.of (AlgebraicClosure k))) :=
  ⟨show pullback _ _ ⟶ _ from pullback.snd _ _⟩

/-- In the Betti context there is no base change: `Spec F₂` has no map to `Spec F̄₂`.
Catalogue: rt-not-convention-h-singular-de-rham-tale-cohomology-according-cont. -/
theorem betti_cohomologySpace_not_over_closure :
    IsEmpty (SheafContext.betti.cohomologySpace (𝟙 (Spec (CommRingCat.of (ZMod 2)))) ⟶
      Spec (CommRingCat.of (AlgebraicClosure (ZMod 2)))) := by
  refine ⟨fun g => ?_⟩
  let g' : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of (AlgebraicClosure (ZMod 2))) := g
  have hinj := (Spec.preimage g').hom.injective
  have : Finite (AlgebraicClosure (ZMod 2)) := Finite.of_injective _ hinj
  exact not_finite (AlgebraicClosure (ZMod 2))

/-- The trivial exhaustion of `X` by `X` itself. -/
def trivialExhaustion (X : TopCat.{u}) : X.Exhaustion where
  piece _ := univ
  isClosed_piece _ := isClosed_univ
  monotone_piece _ _ _ := le_rfl
  iUnion_piece := iUnion_const _
  isClosed_of s h := by simpa using h 0

/-- The affine Grassmannian of `G = G_m` over `ℂ`, reduced: the discrete lattice
`X_*(G_m) = ℤ`, exhausted by the finite closed pieces `Gr_{≤ i} = {n : |n| ≤ i}` (unions of the
Schubert points `Gr_n`). A genuine ind-variety whose pieces never reach `X`.
Catalogue: rt-def-constructible-derived-categories-d-d-d. -/
def grGmExhaustion : (TopCat.of ℤ).Exhaustion where
  piece i := Icc (-(i : ℤ)) i
  isClosed_piece _ := isClosed_discrete _
  monotone_piece i j h := Icc_subset_Icc (by simp [h]) (by simp [h])
  iUnion_piece := eq_univ_of_forall fun n => mem_iUnion.2 ⟨n.natAbs, by
    simp only [mem_Icc]
    omega⟩
  isClosed_of s _ := isClosed_discrete s

/-- No piece of `Gr_{G_m}` is all of `Gr_{G_m}`: the exhaustion is not stationary.
Catalogue: rt-def-constructible-derived-categories-d-d-d. -/
theorem grGmExhaustion_piece_ne_univ (i : ℕ) : grGmExhaustion.piece i ≠ univ := fun h => by
  have : ((i : ℤ) + 1) ∈ grGmExhaustion.piece i := h ▸ mem_univ _
  change _ ∈ Icc _ _ at this
  simp only [mem_Icc] at this
  omega

section Single

variable {X : TopCat.{0}} {E : X.Exhaustion} (P : AlgebraicPieces E) {k : Type} [Field k]
  [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} k))]

/-- The zero sheaf is constructible. -/
theorem isConstructibleSheaf_of_isZero {Y : Scheme.{0}} (s : Y ⟶ Spec (.of ℂ))
    {F : (TopCat.of (Scheme.ComplexPoints Y s)).Sheaf (ModuleCat.{0} k)} (h : IsZero F) :
    Scheme.IsConstructibleSheaf s F :=
  ⟨Unit, inferInstance, fun _ ↦ univ, fun _ ↦ isClosed_univ.isLocallyClosed,
    fun _ _ h ↦ (h rfl).elim, iUnion_const _, fun _ ↦ ComplementaryLemmas.isLocalSystemOn_of_isZero h _⟩

/-- A sheaf in degree `0` lies in `D(X)` exactly if it vanishes off a piece and is constructible on
it. -/
theorem constructibleComplexes_singleFunctor_iff (F : X.Sheaf (ModuleCat.{0} k)) :
    E.constructibleComplexes P k ((DerivedCategory.singleFunctor _ 0).obj F) ↔
      ∃ i, (∀ x ∉ E.piece i, IsZero (F.presheaf.stalk x)) ∧ Scheme.IsConstructibleSheaf
        (P.structureMap i) ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (P.inclusion i)).obj F) := by
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (X.Sheaf (ModuleCat.{0} k)) 0).app F
  let Γ (x : X) := TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x
  refine ⟨fun ⟨_, i, h⟩ ↦ ⟨i, fun x hx ↦ ((h 0).1 x hx).of_iso ((Γ x).mapIso e.symm),
    ComplementaryLemmas.isConstructibleSheaf_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e) (h 0).2⟩,
    fun ⟨i, h₁, h₂⟩ ↦ ⟨ComplementaryLemmas.bounded_singleFunctor F, i, fun n ↦ ?_⟩⟩
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨fun x hx ↦ (h₁ x hx).of_iso ((Γ x).mapIso e),
      ComplementaryLemmas.isConstructibleSheaf_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e.symm) h₂⟩
  · have h : IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((DerivedCategory.singleFunctor _ 0).obj F)) := by
      obtain hn | hn := lt_or_gt_of_ne hn
      · exact DerivedCategory.isZero_of_isGE _ 0 n hn
      · exact DerivedCategory.isZero_of_isLE _ 0 n hn
    exact ⟨fun x _ ↦ (Γ x).map_isZero h, isConstructibleSheaf_of_isZero _
      ((TopCat.Sheaf.pullback _ _).map_isZero h)⟩

/-- The constant sheaf on a closed subset of `X` that comes from a closed subset of some `Xᵢ` lies
in `D(X)`. -/
theorem constructibleComplexes_closedConstant {i : ℕ} {C : Set (P.scheme i)} (hC : IsClosed C)
    {Z : Set X} (hZ : IsClosed Z)
    (h : Z = P.inclusion i '' Scheme.analyticPreimage (P.structureMap i) C) :
    E.constructibleComplexes P k ((DerivedCategory.singleFunctor _ 0).obj
      (closedConstant Z (ModuleCat.of k k))) := by
  refine (constructibleComplexes_singleFunctor_iff P _).2 ⟨i, fun x hx ↦
    ComplementaryLemmas.isZero_stalk_subspaceImage hZ _ fun hxZ ↦ hx ?_, Bool, inferInstance,
    fun b ↦ cond b C Cᶜ, ?_, ?_, ?_, fun b ↦
      ComplementaryLemmas.isLocalSystemOn_pullback _ (S := cond b Z Zᶜ) ?_
        (ComplementaryLemmas.isLocalSystemOn_closedConstant_of_subset_or_disjoint hZ _ ?_)⟩
  · obtain ⟨p, -, rfl⟩ := h ▸ hxZ
    exact (P.homeomorph i p).2
  · rintro (_ | _)
    exacts [hC.isOpen_compl.isLocallyClosed, hC.isLocallyClosed]
  · rintro (_ | _) (_ | _) hb
    exacts [(hb rfl).elim, disjoint_compl_left, disjoint_compl_right, (hb rfl).elim]
  · exact eq_univ_of_forall fun x ↦ mem_iUnion.2 <| by
      by_cases hx : x ∈ C
      exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · intro p hp
    cases b
    · intro hpZ
      obtain ⟨q, hq, hqp⟩ := h ▸ hpZ
      obtain rfl := (P.homeomorph i).injective (Subtype.ext hqp)
      exact hp default (hq default)
    · exact h ▸ mem_image_of_mem _ hp
  · cases b
    exacts [.inr disjoint_compl_left, .inl subset_rfl]

/-- The constant sheaf on each piece lies in `D(X)`. -/
theorem constructibleComplexes_closedConstant_piece (i : ℕ) :
    E.constructibleComplexes P k ((DerivedCategory.singleFunctor _ 0).obj
      (closedConstant (E.piece i) (ModuleCat.of k k))) := by
  refine constructibleComplexes_closedConstant P (i := i) isClosed_univ (E.isClosed_piece i) ?_
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · exact ⟨(P.homeomorph i).symm ⟨x, hx⟩, fun _ ↦ trivial,
      congrArg Subtype.val ((P.homeomorph i).apply_symm_apply ⟨x, hx⟩)⟩
  · rintro _ ⟨p, -, rfl⟩
    exact (P.homeomorph i p).2

/-- A sheaf with a nonzero stalk off each piece does not lie in `D(X)`. -/
theorem not_constructibleComplexes_singleFunctor {F : X.Sheaf (ModuleCat.{0} k)}
    (h : ∀ i, ∃ x ∉ E.piece i, ¬ IsZero (F.presheaf.stalk x)) :
    ¬ E.constructibleComplexes P k ((DerivedCategory.singleFunctor _ 0).obj F) := fun hF ↦ by
  obtain ⟨i, hi, -⟩ := (constructibleComplexes_singleFunctor_iff P F).1 hF
  obtain ⟨x, hx, hx'⟩ := h i
  exact hx' (hi x hx)

end Single

section Affine

/-- The infinite-dimensional affine space with the affine spaces as pieces. -/
def affineExhaustion : (TopCat.of InfiniteAffine).Exhaustion where
  piece := InfiniteAffine.piece
  isClosed_piece := InfiniteAffine.isClosed_piece
  monotone_piece := InfiniteAffine.monotone_piece
  iUnion_piece := InfiniteAffine.iUnion_piece
  isClosed_of := InfiniteAffine.isClosed_of_forall_inter_piece

/-- The infinite-dimensional affine space as an ind-variety. -/
def affinePieces : AlgebraicPieces affineExhaustion where
  scheme := InfiniteAffine.scheme
  structureMap := InfiniteAffine.structureMap
  locallyOfFiniteType _ := inferInstance
  quasiCompact _ := inferInstance
  step := InfiniteAffine.step
  isClosedImmersion_step _ := inferInstance
  step_comp_structureMap := InfiniteAffine.step_comp_structureMap
  homeomorph := InfiniteAffine.pieceHomeomorph
  homeomorph_step := InfiniteAffine.pieceHomeomorph_step

variable {k : Type} [Field k]
  [HasDerivedCategory.{w} ((TopCat.of InfiniteAffine).Sheaf (ModuleCat.{0} k))]

/-- The constant sheaf on the infinite-dimensional affine space does not lie in its constructible
derived category. -/
theorem not_constructibleComplexes_affine :
    ¬ affineExhaustion.constructibleComplexes affinePieces k
      ((DerivedCategory.singleFunctor _ 0).obj
        (constantSheafObj k (TopCat.of InfiniteAffine) (ModuleCat.of k k))) := by
  refine not_constructibleComplexes_singleFunctor _ fun n ↦ ?_
  refine ⟨InfiniteAffine.incl (n + 1) 1, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h n le_rfl
    simp [InfiniteAffine.incl] at this
  · have := ModuleCat.subsingleton_of_isZero (h.of_iso
      (TopCat.constantSheafStalkIso (TopCat.of InfiniteAffine) (ModuleCat.of k k) _).symm)
    exact not_subsingleton k this

/-- The skyscraper sheaf at the point `(1, 0, 0, …)` lies in the constructible derived category of
the infinite-dimensional affine space. -/
theorem constructibleComplexes_affine_point :
    affineExhaustion.constructibleComplexes affinePieces k
      ((DerivedCategory.singleFunctor _ 0).obj (closedConstant (X := TopCat.of InfiniteAffine)
        {InfiniteAffine.incl 1 1} (ModuleCat.of k k))) := by
  refine constructibleComplexes_closedConstant affinePieces (i := 1)
    (C := PrimeSpectrum.zeroLocus {MvPolynomial.X 0 - 1})
    (PrimeSpectrum.isClosed_zeroLocus _) ?_ ?_
  · have := (InfiniteAffine.isClosedEmbedding_incl 1).isClosedMap _ (isClosed_singleton (x := 1))
    rwa [image_singleton] at this
  · obtain ⟨e, he⟩ := InfiniteAffine.exists_homeomorph_point 1
    have key (a : Fin 1 → ℂ) : InfiniteAffine.point 1 a ∈ Scheme.analyticPreimage
        (InfiniteAffine.structureMap 1) (PrimeSpectrum.zeroLocus {MvPolynomial.X 0 - 1}) ↔
          a = 1 := by
      have h (x : Spec (.of ℂ)) : (InfiniteAffine.point 1 a).1 x ∈ PrimeSpectrum.zeroLocus
          {MvPolynomial.X (R := ℂ) (0 : Fin 1) - 1} ↔ a 0 - 1 ∈ x.asIdeal := by
        refine (PrimeSpectrum.mem_zeroLocus _ _).trans (singleton_subset_iff.trans ?_)
        change MvPolynomial.eval a (MvPolynomial.X 0 - 1) ∈ x.asIdeal ↔ _
        rw [map_sub, map_one, MvPolynomial.eval_X]
      refine ⟨fun ha ↦ funext fun i ↦ ?_, ?_⟩
      · obtain rfl := Subsingleton.elim i 0
        exact sub_eq_zero.1 ((h (⊥ : PrimeSpectrum ℂ)).1 (ha (⊥ : PrimeSpectrum ℂ)))
      · rintro rfl x
        exact (h x).2 (by simp)
    refine Subset.antisymm (singleton_subset_iff.2
      ⟨InfiniteAffine.point 1 1, (key 1).2 rfl, InfiniteAffine.pieceHomeomorph_point 1 1⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective p
    rw [he] at hp ⊢
    obtain rfl := (key a).1 hp
    exact InfiniteAffine.pieceHomeomorph_point 1 1

end Affine

section Trivial

variable {k : Type} [Field k]

/-- The pullback along the identity. -/
def pullbackIdentityIso {X : TopCat.{0}} (F : X.Sheaf (ModuleCat.{0} k)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 X)).obj F ≅ F :=
  have := TopCat.Sheaf.Microlocal.isIso_inducingCounit (R := k) (i := 𝟙 X) .id
  (asIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (𝟙 X)).counit).app F

variable {Y : Scheme.{0}} (s : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s] [QuasiCompact s]

/-- A scheme of finite type over `ℂ` as an ind-variety. -/
def trivialPieces : AlgebraicPieces (trivialExhaustion (TopCat.of (Scheme.ComplexPoints Y s))) where
  scheme _ := Y
  structureMap _ := s
  locallyOfFiniteType _ := inferInstance
  quasiCompact _ := inferInstance
  step _ := 𝟙 Y
  isClosedImmersion_step _ := inferInstance
  step_comp_structureMap _ := Category.id_comp s
  homeomorph _ := (Homeomorph.Set.univ _).symm
  homeomorph_step _ p := Subtype.ext (Category.comp_id p.1)

/-- For a scheme of finite type over `ℂ`, `D(X)` is the usual category of bounded complexes with
constructible cohomology. -/
theorem trivialExhaustion_constructibleComplexes_iff
    [HasDerivedCategory.{w} ((TopCat.of (Scheme.ComplexPoints Y s)).Sheaf (ModuleCat.{0} k))]
    (K : DerivedCategory ((TopCat.of (Scheme.ComplexPoints Y s)).Sheaf (ModuleCat.{0} k))) :
    (trivialExhaustion _).constructibleComplexes (trivialPieces s) k K ↔
      DerivedCategory.TStructure.t.bounded K ∧ Scheme.constructibleComplexes s k K :=
  ⟨fun ⟨hb, _, h⟩ ↦ ⟨hb, fun n ↦
      ComplementaryLemmas.isConstructibleSheaf_of_iso (pullbackIdentityIso _) (h n).2⟩,
    fun ⟨hb, h⟩ ↦ ⟨hb, 0, fun n ↦ ⟨fun x hx ↦ (hx (mem_univ x)).elim,
      ComplementaryLemmas.isConstructibleSheaf_of_iso (pullbackIdentityIso _).symm (h n)⟩⟩⟩

end Trivial

section Shift

/-- Re-indexing the pieces `Xᵢ ↦ Xᵢ₊₁`: the same ind-variety. -/
def shiftExhaustion {X : TopCat.{u}} (E : X.Exhaustion) : X.Exhaustion where
  piece i := E.piece (i + 1)
  isClosed_piece i := E.isClosed_piece (i + 1)
  monotone_piece i j h := E.monotone_piece (by omega)
  iUnion_piece := eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (E.iUnion_piece.symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨i, E.monotone_piece (Nat.le_succ i) hi⟩
  isClosed_of s h := E.isClosed_of s fun i => by
    have := (h i).inter (E.isClosed_piece i)
    rwa [inter_assoc, inter_eq_right.2 (E.monotone_piece (Nat.le_succ i))] at this

variable {X : TopCat.{0}} {E : X.Exhaustion} (P : AlgebraicPieces E)

/-- The schemes `Xᵢ₊₁` as pieces of the same ind-variety. -/
def shiftPieces :
    AlgebraicPieces (shiftExhaustion E) where
  scheme i := P.scheme (i + 1)
  structureMap i := P.structureMap (i + 1)
  locallyOfFiniteType i := P.locallyOfFiniteType (i + 1)
  quasiCompact i := P.quasiCompact (i + 1)
  step i := P.step (i + 1)
  isClosedImmersion_step i := P.isClosedImmersion_step (i + 1)
  step_comp_structureMap i := P.step_comp_structureMap (i + 1)
  homeomorph i := P.homeomorph (i + 1)
  homeomorph_step i := P.homeomorph_step (i + 1)

variable {k : Type} [Field k]

/-- A sheaf that vanishes off `Xᵢ` is constructible on `Xᵢ₊₁` exactly if it is on `Xᵢ`. -/
theorem isConstructibleSheaf_step_iff {F : X.Sheaf (ModuleCat.{0} k)} {i : ℕ}
    (h : ∀ x ∉ E.piece i, IsZero (F.presheaf.stalk x)) :
    Scheme.IsConstructibleSheaf (P.structureMap (i + 1))
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (P.inclusion (i + 1))).obj F) ↔
      Scheme.IsConstructibleSheaf (P.structureMap i)
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (P.inclusion i)).obj F) := by
  have := P.isClosedImmersion_step i
  have e : Scheme.complexPointsHom (P.step i) (P.step_comp_structureMap i) ≫ P.inclusion (i + 1) =
      P.inclusion i := TopCat.ext (P.homeomorph_step i)
  let e' := (TopCat.Sheaf.Microlocal.pullbackCompIso k
    (Scheme.complexPointsHom (P.step i) (P.step_comp_structureMap i)) (P.inclusion (i + 1))).app F
  rw [← ComplementaryLemmas.isConstructibleSheaf_pullback_iff (P.step i) (P.step_comp_structureMap i), ← e]
  · exact ⟨ComplementaryLemmas.isConstructibleSheaf_of_iso e',
      ComplementaryLemmas.isConstructibleSheaf_of_iso e'.symm⟩
  · refine fun y hy ↦ (h _ fun hy' ↦ hy ?_).of_iso
      ((TopCat.Sheaf.Microlocal.pullbackStalkIso (R := k) (P.inclusion (i + 1)) y).app F)
    refine ⟨(P.homeomorph i).symm ⟨_, hy'⟩, (P.homeomorph (i + 1)).injective (Subtype.ext ?_)⟩
    rw [P.homeomorph_step, Homeomorph.apply_symm_apply]
    rfl

/-- `D(X)` does not change when `X₀` is left out. -/
theorem constructibleComplexes_shiftPieces_iff [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} k))]
    (K : DerivedCategory (X.Sheaf (ModuleCat.{0} k))) :
    (shiftExhaustion E).constructibleComplexes (shiftPieces P) k K ↔
      E.constructibleComplexes P k K :=
  ⟨fun ⟨hb, i, h⟩ ↦ ⟨hb, i + 1, h⟩, fun ⟨hb, i, h⟩ ↦ ⟨hb, i, fun n ↦
    ⟨fun x hx ↦ (h n).1 x fun hx' ↦ hx (E.monotone_piece i.le_succ hx'),
      (isConstructibleSheaf_step_iff P (h n).1).2 (h n).2⟩⟩⟩

end Shift

variable {k : Type} [Field k] {Λ : Type} [AddCommGroup Λ]

/-- Scalar monodromy on `k`-vector spaces through a character `χ` of `Λ × Λ`. -/
def scalarMonodromy (χ : Multiplicative (Λ × Λ) →* kˣ) :
    MonodromicStructure k Λ (ModuleCat.{0} k) where
  monodromy F := (Units.map (algebraMap k (End F)).toMonoidHom).comp χ
  comm f l := by
    change f ≫ ((χ l : k) • 𝟙 _) = ((χ l : k) • 𝟙 _) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- For `G` commutative, `g ↦ ρ(g)` as a monoid map `G →* End A` in `Rep k G`. -/
def repMonodromy {G : Type} [CommGroup G] (A : Rep.{0} k G) : G →* End A where
  toFun g := Rep.ofHom (X := A.V) (ρ := A.ρ) (σ := A.ρ)
    (LinearMap.intertwiningMap_of_isIntertwiningMap A.ρ A.ρ (A.ρ g) (fun h v => by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]))
  map_one' := by apply Rep.hom_ext; ext v; simp [End.one_def]
  map_mul' g h := by apply Rep.hom_ext; ext v; simp [End.mul_def]

/-- Local systems of `ℂ`-vector spaces on `T × T`, `T = G_m(ℂ) = ℂˣ`: the category
`Rep ℂ π₁(T × T) = Rep ℂ (ℤ × ℤ)`, `Λ = X_*(G_m) = ℤ`, each local system carrying its own
monodromy along the loops of `T × T`. The `T²`-monodromic sheaves on `T²` itself.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
def torusLocalSystems : MonodromicStructure ℂ ℤ (Rep.{0} ℂ (Multiplicative (ℤ × ℤ))) where
  monodromy F := (repMonodromy F).toHomUnits
  comm f l := by
    apply Rep.hom_ext; ext v
    simp [repMonodromy, Rep.hom_comm_apply]

/-- The character `(λ₁, λ₂) ↦ θ₁(λ₁) θ₂(λ₂)` of `Λ × Λ`. -/
def pairChar (θ₁ θ₂ : Multiplicative Λ →* kˣ) : Multiplicative (Λ × Λ) →* kˣ :=
  θ₁.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.fst Λ Λ)) *
    θ₂.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.snd Λ Λ))

/-- With monodromy acting by the scalars `(θ₁, θ₂)`, every object lies in `D_{θ₁,θ₂}`.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
theorem scalarMonodromy_hasGeneralizedEigenvalues (θ₁ θ₂ : Multiplicative Λ →* kˣ)
    (F : ModuleCat.{0} k) :
    (scalarMonodromy (pairChar θ₁ θ₂)).HasGeneralizedEigenvalues θ₁ θ₂ F := by
  intro l
  refine ⟨?_, ?_⟩ <;> convert (IsNilpotent.zero : IsNilpotent (0 : End F)) using 1 <;>
    simp [scalarMonodromy, pairChar]

/-- If the monodromy acts on the line `k` by `θ₁' ≠ θ₁`, the line is not in `D_{θ₁,θ₂}`.
Catalogue: rt-def-category-d-1-2-i-monodromic-sheaves-fixed-generalized-monodr. -/
theorem not_hasGeneralizedEigenvalues_of_ne (θ₁ θ₁' θ₂ : Multiplicative Λ →* kˣ) (l : Λ)
    (h : θ₁' (Multiplicative.ofAdd l) ≠ θ₁ (Multiplicative.ofAdd l)) :
    ¬ (scalarMonodromy (pairChar θ₁' θ₂)).HasGeneralizedEigenvalues θ₁ θ₂ (ModuleCat.of k k) := by
  intro hF
  obtain ⟨n, hn⟩ := (hF l).1
  have : Nontrivial (End (ModuleCat.of k k)) := ⟨⟨0, 1, fun h0 => by
    have := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k)) h0
    simp [End.one_def] at this⟩⟩
  have key : ((scalarMonodromy (pairChar θ₁' θ₂)).monodromy (ModuleCat.of k k)
      (Multiplicative.ofAdd (l, 0)) : End (ModuleCat.of k k)) -
      algebraMap k _ (θ₁ (Multiplicative.ofAdd l)) = algebraMap k (End (ModuleCat.of k k))
        ((θ₁' (Multiplicative.ofAdd l) : k) - θ₁ (Multiplicative.ofAdd l)) := by
    simp [scalarMonodromy, pairChar, map_sub]
  rw [key, ← map_pow] at hn
  have h0 := eq_zero_of_pow_eq_zero
    ((algebraMap k (End (ModuleCat.of k k))).injective (hn.trans (map_zero _).symm))
  exact h (Units.ext (sub_eq_zero.mp h0))

open MvPolynomial EquivariantCohomology

/-- `Wᵢ ⊆ Wⱼ` for `i ≤ j`: the canonical filtration is increasing.
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
theorem canonicalFiltration_mono {K σ E : Type u} [Field K] [AddCommGroup E]
    [Module (MvPolynomial σ K) E] [Module K E] [IsScalarTower K (MvPolynomial σ K) E]
    (t : σ → K) (H : ℤ → Submodule K E) {i j : ℤ} (hij : i ≤ j) :
    canonicalFiltration t E H i ≤ canonicalFiltration t E H j :=
  Submodule.map_mono (iSup₂_mono' fun a ha => ⟨a, ha.trans hij, le_rfl⟩)

open scoped Classical in
/-- `H_T^*(pt) = ℚ[x]` for `T = G_m`, graded with `x` in degree `2`. -/
def ptGrading : ℤ → Submodule ℚ (MvPolynomial Unit ℚ) := fun j =>
  if 0 ≤ j ∧ Even j then homogeneousSubmodule Unit ℚ (j / 2).toNat else ⊥

/-- The point `t = 1` of `𝔱 = ℚ`. -/
abbrev tOne : Unit → ℚ := fun _ => 1

/-- In `H_1(pt) = ℚ[x]/(x - 1)` the class of `x` is the class of `1`.
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
theorem specialization_X_eq_one :
    (Submodule.Quotient.mk (MvPolynomial.X () : MvPolynomial Unit ℚ) :
      specialization tOne (MvPolynomial Unit ℚ)) = Submodule.Quotient.mk 1 := by
  rw [Submodule.Quotient.eq]
  have hmem : MvPolynomial.X () - 1 ∈ RingHom.ker (eval tOne) := by simp [RingHom.mem_ker]
  have := Submodule.smul_mem_smul hmem (Submodule.mem_top (x := (1 : MvPolynomial Unit ℚ)))
  simpa only [smul_eq_mul, mul_one] using this

/-- `W_{-1} H_1(pt) = 0`: nothing lives in negative degree.
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
theorem canonicalFiltration_pt_neg_one :
    canonicalFiltration tOne (MvPolynomial Unit ℚ) ptGrading (-1) = ⊥ := by
  have : (⨆ j ≤ (-1 : ℤ), ptGrading j) = ⊥ := by
    refine iSup₂_eq_bot.mpr fun j hj => ?_
    have hj' : ¬ (0 ≤ j) := by omega
    simp [ptGrading, hj']
  rw [canonicalFiltration, this, Submodule.map_bot]

/-- `W_0 H_1(pt) = H_1(pt)`: every class is the class of a constant.
Catalogue: rt-def-canonical-filtration-specialized-equivariant-cohomology. -/
theorem canonicalFiltration_pt_zero :
    canonicalFiltration tOne (MvPolynomial Unit ℚ) ptGrading 0 = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine Submodule.mem_map.mpr ⟨C (eval tOne p), ?_, ?_⟩
  · refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl ?_)
    simp [ptGrading]
  · simp only [LinearMap.restrictScalars_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    have hmem : C (eval tOne p) - p ∈ RingHom.ker (eval tOne) := by simp [RingHom.mem_ker]
    have := Submodule.smul_mem_smul hmem (Submodule.mem_top (x := (1 : MvPolynomial Unit ℚ)))
    simpa only [smul_eq_mul, mul_one] using this

variable {A : Type u} [Ring A] (H : TopCat.{u}ᵒᵖ ⥤ ModuleCat.{u} A)

/-- Stabilisation: if the restrictions `H^k(Xᵢ₊₁) → H^k(Xᵢ)` are isomorphisms for `i ≥ i₀`, then
`H^k(X) ≅ H^k(Xᵢ₀)` (for `Gr`, `i₀ = i(k)` by the Bruhat cells).
Catalogue: rt-def-cohomology-h-k-grassmannian. -/
theorem cohomology_of_stable {X : TopCat.{u}} (E : X.Exhaustion) (i₀ : ℕ)
    (h : ∀ i, i₀ ≤ i → IsIso (H.map (E.pieces.map (homOfLE (Nat.le_succ i))).op)) :
    Nonempty (E.cohomology H ≅ H.obj (op (E.pieces.obj i₀))) := by
  have hc : (E.pieces.op ⋙ H).IsEventuallyConstantTo (op i₀) := by
    intro j f
    have key : ∀ k (hk : i₀ ≤ k), IsIso (H.map (E.pieces.map (homOfLE hk)).op) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using (inferInstance : IsIso (𝟙 (H.obj (op (E.pieces.obj i₀)))))
      | succ k hk ih =>
        have := h k hk
        have e : homOfLE (show i₀ ≤ k + 1 by omega) =
          homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
        rw [e, Functor.map_comp, op_comp, Functor.map_comp]
        infer_instance
    exact key j.unop (leOfHom f.unop)
  exact ⟨(limit.isLimit _).conePointUniqueUpToIso hc.isLimitCone⟩

/-- For the trivial exhaustion (`X` a variety), `H^k(X)` is the cohomology of `X`.
Catalogue: rt-def-cohomology-h-k-grassmannian. -/
theorem cohomology_trivialExhaustion (Y : TopCat.{u}) :
    Nonempty ((trivialExhaustion Y).cohomology H ≅ H.obj (op Y)) := by
  have : ∀ (i j : ℕᵒᵖ) (f : i ⟶ j), IsIso (((trivialExhaustion Y).pieces.op ⋙ H).map f) :=
    fun i j f => by
      have h1 : IsIso ((trivialExhaustion Y).pieces.map f.unop) :=
        (inferInstance : IsIso (𝟙 (TopCat.of (univ : Set Y))))
      change IsIso (H.map ((trivialExhaustion Y).pieces.map f.unop).op)
      infer_instance
  exact ⟨IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (limitOfDiagramTerminal isInitialBot.op _) ≪≫
    (H.mapIso (TopCat.isoOfHomeo (Homeomorph.Set.univ Y)).op).symm⟩

end ConventionsSanity

end
