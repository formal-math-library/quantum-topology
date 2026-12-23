import Canon.AlgebraicGeometry.AffineGrassmannian.Convolution
import Canon.Lemmas.ComplementaryLemmas.Grassmannian.TrivialPosition
import Canon.Lemmas.ComplementaryLemmas.SplitReductive.MultiplicativeGroup

/-!
# Tests for twisted products of Schubert varieties

* Over a reduced `k`-algebra the points of `Gr_{≤μ₁} ×̃ ⋯ ×̃ Gr_{≤μₙ}` and of its cell are those
  whose relative positions at all points of the spectrum are `≤ μᵢ`, respectively `μᵢ`.
* For `𝔾_m` over a field the loop `t^l` lies in the cell of `l` and in no other.
* Over any `k`-algebra, for `μ = 0`, the gluing maps `βᵢ` of a point of the cell extend over the
  disc. So a point over the dual numbers glued by the loop `1 + ε t⁻¹` of `𝔾_m` does not lie in the
  Schubert variety of `0`, though its relative position is trivial at every point of the spectrum.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra ComplementaryLemmas

namespace AlgebraicGeometry.ConvolutionGrassmannian

section General

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {R S T : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- Base change of loops along a composite. -/
lemma map_loopMap (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) (g : LoopGroup k H R) :
    LoopGroup.map k H ψ (LoopGroup.map k H φ g) = LoopGroup.map k H (ψ.comp φ) g :=
  rfl

/-- Base change of loops carries arcs to arcs. -/
lemma map_mem_range (φ : R →ₐ[k] S) {g : LoopGroup k H R}
    (hg : g ∈ (ArcGroup.toLoopGroup k H R).range) :
    LoopGroup.map k H φ g ∈ (ArcGroup.toLoopGroup k H S).range := by
  rw [mem_range_toLoopGroup_iff] at hg ⊢
  exact fun h m hm => (congrArg φ (hg h m hm)).trans (map_zero φ)

/-- Base change of loops respects double cosets of arcs. -/
lemma mk_map_eq (φ : R →ₐ[k] S) {g g' : LoopGroup k H R}
    (h : (DoubleCoset.mk _ _ g : DoubleCoset.Quotient
      ((ArcGroup.toLoopGroup k H R).range : Set (LoopGroup k H R))
      (ArcGroup.toLoopGroup k H R).range) = DoubleCoset.mk _ _ g') :
    (DoubleCoset.mk _ _ (LoopGroup.map k H φ g) : DoubleCoset.Quotient
      ((ArcGroup.toLoopGroup k H S).range : Set (LoopGroup k H S))
      (ArcGroup.toLoopGroup k H S).range) = DoubleCoset.mk _ _ (LoopGroup.map k H φ g') := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (DoubleCoset.eq _ _ _ _).1 h
  exact (DoubleCoset.eq _ _ _ _).2 ⟨_, map_mem_range φ ha, _, map_mem_range φ hb, by
    rw [map_mul, map_mul]⟩

/-- The loop of `βᵢ` in some trivialisations over the disc. -/
lemma exists_loop (a : ConvolutionGrassmannian.{u} k H n R) (i : Fin n) :
    ∃ (g : LoopGroup k H R) (φ₁ : (a.E i.succ).Triv) (φ₂ : (a.E i.castSucc).Triv),
      a.β i ((a.E i.castSucc).restrict φ₂) = g • (a.E i.succ).restrict φ₁ :=
  ⟨_, Classical.arbitrary _, Classical.arbitrary _, (sdiv_smul _ _).symm⟩

/-- Isomorphic points have the same relative positions. -/
lemma relativePosition_eq_of_hom {a b : ConvolutionGrassmannian.{u} k H n R} (f : a ⟶ b)
    (i : Fin n) : DiscTorsor.relativePosition (a.β i) = DiscTorsor.relativePosition (b.β i) := by
  obtain ⟨g, φ₁, φ₂, h⟩ := exists_loop a i
  rw [relativePosition_of_smul h]
  refine (relativePosition_of_smul (φ₁ := f.trivMap _ φ₁) (φ₂ := f.trivMap _ φ₂) ?_).symm
  rw [← f.restrict_comm, ← f.restrict_comm, ← f.β_comm, h, map_smul]

/-- A map from a ring to an algebraically closed field factors through the algebraic closure of a
residue field. -/
lemma exists_algebraicClosure_map {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (χ : R →ₐ[k] K) : ∃ (y : PrimeSpectrum R)
      (η : AlgebraicClosure y.asIdeal.ResidueField →ₐ[k] K),
      η.comp ((IsScalarTower.toAlgHom k y.asIdeal.ResidueField _).comp
        (IsScalarTower.toAlgHom k R y.asIdeal.ResidueField)) = χ := by
  obtain ⟨y, hy⟩ : ∃ y : PrimeSpectrum R, y.asIdeal = RingHom.ker χ :=
    ⟨⟨_, RingHom.ker_isPrime χ⟩, rfl⟩
  let η₀ : y.asIdeal.ResidueField →ₐ[k] K := Ideal.ResidueField.liftₐ y.asIdeal χ hy.le
    fun a ha => IsUnit.mk0 (χ a) fun h => ha (hy ▸ h)
  let _ : Algebra y.asIdeal.ResidueField K := η₀.toRingHom.toAlgebra
  have : IsScalarTower k y.asIdeal.ResidueField K :=
    IsScalarTower.of_algebraMap_eq fun r => (η₀.commutes r).symm
  let l : AlgebraicClosure y.asIdeal.ResidueField →ₐ[y.asIdeal.ResidueField] K := IsAlgClosed.lift
  exact ⟨y, l.restrictScalars k, AlgHom.ext fun r => (l.commutes _).trans
    (Ideal.ResidueField.liftₐ_algebraMap _ _ _ _ _)⟩

/-- The loops of isomorphic base changes have the same double coset. -/
lemma mk_map_eq_of_hom {φ : R →ₐ[k] T} {ψ : S →ₐ[k] T} {a : ConvolutionGrassmannian.{u} k H n R}
    {b : ConvolutionGrassmannian.{u} k H n S} (e : a.baseChange φ ⟶ b.baseChange ψ) {i : Fin n}
    {g : LoopGroup k H R} {φ₁ : (a.E i.succ).Triv} {φ₂ : (a.E i.castSucc).Triv}
    (h : a.β i ((a.E i.castSucc).restrict φ₂) = g • (a.E i.succ).restrict φ₁)
    {g' : LoopGroup k H S} {φ₁' : (b.E i.succ).Triv} {φ₂' : (b.E i.castSucc).Triv}
    (h' : b.β i ((b.E i.castSucc).restrict φ₂') = g' • (b.E i.succ).restrict φ₁') :
    (DoubleCoset.mk _ _ (LoopGroup.map k H φ g) : DoubleCoset.Quotient
      ((ArcGroup.toLoopGroup k H T).range : Set (LoopGroup k H T))
      (ArcGroup.toLoopGroup k H T).range) = DoubleCoset.mk _ _ (LoopGroup.map k H ψ g') :=
  (relativePosition_of_smul (baseChangeHom_of_smul φ h)).symm.trans
    ((relativePosition_eq_of_hom e i).trans (relativePosition_of_smul (baseChangeHom_of_smul ψ h')))

/-- A map to a field under which `f` is not zero extends to the localization away from `f`. -/
lemma exists_localizationAway_map {K : Type u} [Field K] [Algebra k K] {f : R} (ι : R →ₐ[k] K)
    (hf : ι f ≠ 0) : ∃ θ : Localization.Away f →ₐ[k] K,
      θ.comp (IsScalarTower.toAlgHom k R (Localization.Away f)) = ι := by
  have hι (r : Submonoid.powers f) : IsUnit (ι r) := by
    obtain ⟨_, m, rfl⟩ := r
    exact IsUnit.mk0 _ ((map_pow ι f m).trans_ne (pow_ne_zero m hf))
  exact ⟨IsLocalization.liftAlgHom (M := Submonoid.powers f) hι,
    AlgHom.ext fun r => IsLocalization.lift_eq hι r⟩

/-- The relative positions of a point at `x` are those, at some point, of each point that it is a
base change of near `x`. -/
lemma exists_relativePositionAt_imp {A : Type u} [CommRing A] [Algebra k A] {x : PrimeSpectrum R}
    {f : R} (hf : f ∉ x.asIdeal) {φ : A →ₐ[k] Localization.Away f}
    {a : ConvolutionGrassmannian.{u} k H n R} {a' : ConvolutionGrassmannian.{u} k H n A}
    (e : a'.baseChange φ ⟶ a.baseChange (IsScalarTower.toAlgHom k R (Localization.Away f))) :
    ∃ y : PrimeSpectrum A, ∀ (i : Fin n) (t : LoopGroup k H k),
      DiscTorsor.relativePositionAt (a'.β i) y = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure y.asIdeal.ResidueField)) t) →
      DiscTorsor.relativePositionAt (a.β i) x = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure x.asIdeal.ResidueField)) t) := by
  obtain ⟨θ, hθ⟩ := exists_localizationAway_map ((IsScalarTower.toAlgHom k x.asIdeal.ResidueField
    (AlgebraicClosure x.asIdeal.ResidueField)).comp
      (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField)) (f := f) fun h => hf (by
    change algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField)
      (algebraMap R x.asIdeal.ResidueField f) = 0 at h
    rw [map_eq_zero] at h
    exact Ideal.algebraMap_residueField_eq_zero.1 h)
  obtain ⟨y, η, hη⟩ := exists_algebraicClosure_map (θ.comp φ)
  refine ⟨y, fun i t ht => ?_⟩
  obtain ⟨g, φ₁, φ₂, h⟩ := exists_loop a i
  obtain ⟨g', φ₁', φ₂', h'⟩ := exists_loop a' i
  rw [relativePositionAt_of_smul h', map_loopMap] at ht
  rw [relativePositionAt_of_smul h, map_loopMap, ← hθ]
  have h1 := mk_map_eq θ (mk_map_eq_of_hom e h' h)
  have h2 := mk_map_eq η ht
  rw [map_loopMap, map_loopMap] at h1 h2
  rw [hη] at h2
  exact h1.symm.trans (h2.trans (congrArg (fun v => DoubleCoset.mk _ _ (LoopGroup.map k H v t))
    (Subsingleton.elim _ _)))

/-- A point over a reduced ring that satisfies a condition lies in the part that it describes. -/
lemma mem_reducedPoints [_root_.IsReduced R]
    {C : ∀ (A : Type u) [CommRing A] [Algebra k A], Set (ConvolutionGrassmannian.{u} k H n A)}
    {a : ConvolutionGrassmannian.{u} k H n R} (ha : a ∈ C R) :
    a ∈ ComplementaryLemmas.ConvolutionGrassmannian.reducedPoints C := fun x =>
  ⟨1, x.asIdeal.ne_top_iff_one.1 x.2.ne_top, R, _, _, inferInstance, _, a, ha, ⟨Iso.refl _⟩⟩

/-- The point of the affine Grassmannian given by a loop `g`, as a point of the product with one
factor: the trivial torsors `E₀` and `E₁`, glued over the punctured disc by `g`. -/
def loopPoint (g : LoopGroup k H R) : ConvolutionGrassmannian.{u} k H 1 R where
  E _ :=
    { Triv := ArcGroup k H R
      GenTriv := LoopGroup k H R
      restrict := ArcGroup.toLoopGroup k H R
      restrict_smul := map_mul _ }
  triv := (1 : ArcGroup k H R)
  β _ := { toFun := fun φ => φ * g, map_smul' := fun a φ => mul_assoc a φ g }

/-- The gluing map of `loopPoint g` is `g` in the trivialisation `1`. -/
lemma loopPoint_β (g : LoopGroup k H R) (i : Fin 1) :
    (loopPoint g).β i (((loopPoint g).E i.castSucc).restrict (1 : ArcGroup k H R)) =
      g • ((loopPoint g).E i.succ).restrict (1 : ArcGroup k H R) := by
  change ArcGroup.toLoopGroup k H R 1 * g = g * ArcGroup.toLoopGroup k H R 1
  rw [map_one, one_mul, mul_one]

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] {G : SplitReductiveGroup k H ι M N} {b : G.rootDatum.Base}
  {μ : Fin n → {ν : N // ∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν}}

/-- Over a reduced ring the points of the twisted product of Schubert varieties are those whose
relative positions at all points of the spectrum are at most `μᵢ`. -/
theorem mem_twistedSchubert_iff [_root_.IsReduced R] (a : ConvolutionGrassmannian.{u} k H n R) :
    a ∈ twistedSchubert G b μ ↔ ∀ (i : Fin n) (x : PrimeSpectrum R), ∃ ν : N,
      (∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν) ∧
      (μ i : N) - ν ∈ AddSubmonoid.closure (G.positiveCoroots b) ∧
      DiscTorsor.relativePositionAt (a.β i) x = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure x.asIdeal.ResidueField))
          (AffineGrassmannian.tPow k H ((G.cocharacter ν).comp G.torus))) := by
  refine ⟨fun ha i x => ?_, fun ha => mem_reducedPoints ha⟩
  obtain ⟨f, hf, A, _, _, _, φ, a', ha', ⟨e⟩⟩ := ha x
  obtain ⟨y, hy⟩ := exists_relativePositionAt_imp hf e.hom
  obtain ⟨ν, h1, h2, h3⟩ := ha' i y
  exact ⟨ν, h1, h2, hy i _ h3⟩

/-- Over a reduced ring the points of the twisted product of Schubert cells are those whose relative
positions at all points of the spectrum are `μᵢ`. -/
theorem mem_twistedSchubertCell_iff [_root_.IsReduced R] (a : ConvolutionGrassmannian.{u} k H n R) :
    a ∈ twistedSchubertCell G b μ ↔ ∀ (i : Fin n) (x : PrimeSpectrum R),
      DiscTorsor.relativePositionAt (a.β i) x = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure x.asIdeal.ResidueField))
          (AffineGrassmannian.tPow k H ((G.cocharacter (μ i : N)).comp G.torus))) := by
  refine ⟨fun ha i x => ?_, fun ha => mem_reducedPoints ha⟩
  obtain ⟨f, hf, A, _, _, _, φ, a', ha', ⟨e⟩⟩ := ha x
  obtain ⟨y, hy⟩ := exists_relativePositionAt_imp hf e.hom
  exact hy i _ (ha' i y)

/-- The twisted product of Schubert cells lies in that of Schubert varieties. -/
theorem twistedSchubertCell_subset :
    (twistedSchubertCell G b μ : Set (ConvolutionGrassmannian.{u} k H n R)) ⊆
      twistedSchubert G b μ := fun a ha x => by
  obtain ⟨f, hf, A, _, _, hA, φ, a', ha', e⟩ := ha x
  exact ⟨f, hf, A, _, _, hA, φ, a', fun i y => ⟨μ i, (μ i).2, by
    rw [sub_self]; exact zero_mem _, ha' i y⟩, e⟩

/-- The zero cocharacter is trivial. -/
lemma cocharacter_zero : (G.cocharacter 0 : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k ℤ) =
    (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k _) :=
  AddMonoidAlgebra.algHom_ext (fun x => by
    change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single x (1 : k)) =
      algebraMap k _ (Coalgebra.counit (R := k) (AddMonoidAlgebra.single x (1 : k)))
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.counit_single,
      CommSemiring.counit_apply, map_one, AddMonoidAlgebra.one_def]
    exact congrArg (AddMonoidAlgebra.single · 1) (map_zero (G.rootDatum.toLinearMap x)))
    (Subsingleton.elim _ _)

/-- The loop `t^0` is trivial. -/
lemma tPow_cocharacter_zero :
    AffineGrassmannian.tPow k H ((G.cocharacter 0).comp G.torus) = 1 := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => ?_))
  change LaurentPolynomial.toLaurentSeriesAlgHom k
    ((G.cocharacter 0 : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k ℤ) (G.torus h)) =
      algebraMap k _ (Coalgebra.counit (R := k) h)
  rw [cocharacter_zero]
  exact (AlgHom.commutes _ _).trans (congrArg _ (CoalgHomClass.counit_comp_apply G.torus h))

/-- A loop that is an arc near every point of the spectrum is an arc. -/
lemma mem_range_of_forall_localization (g : LoopGroup k H R)
    (hg : ∀ x : PrimeSpectrum R, ∃ f ∉ x.asIdeal,
      LoopGroup.map k H (IsScalarTower.toAlgHom k R (Localization.Away f)) g ∈
        (ArcGroup.toLoopGroup k H (Localization.Away f)).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  rw [mem_range_toLoopGroup_iff]
  intro h m hm
  by_contra hne
  have hI : Ideal.span {(g.val.ofConv h : LaurentSeries R).coeff m} ≠ ⊥ :=
    fun h0 => hne (Ideal.span_singleton_eq_bot.1 h0)
  obtain ⟨J, hJ, hJ'⟩ := Ideal.exists_le_maximal
    (Submodule.annihilator (Ideal.span {(g.val.ofConv h : LaurentSeries R).coeff m}))
    fun h0 => hI (Submodule.annihilator_eq_top_iff.1 h0)
  obtain ⟨f, hf, hfg⟩ := hg ⟨J, hJ.isPrime⟩
  have h1 := (mem_range_toLoopGroup_iff _).1 hfg h m hm
  change algebraMap R (Localization.Away f) ((g.val.ofConv h : LaurentSeries R).coeff m) = 0 at h1
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h1
  refine hf (hJ.isPrime.mem_of_pow_mem l (hJ' (Submodule.mem_annihilator.2 fun r hr => ?_)))
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [smul_eq_mul, mul_left_comm, hl, mul_zero]

/-- Over any ring, for `μ = 0`, the gluing maps of a point of the twisted product of Schubert cells
extend over the disc: they carry trivialisations over the disc to trivialisations over the disc. -/
theorem exists_restrict_eq_restrict {a : ConvolutionGrassmannian.{u} k H n R}
    (ha : a ∈ twistedSchubertCell G b fun _ => ⟨0, fun _ _ => (map_zero _).ge⟩) (i : Fin n)
    (φ₂ : (a.E i.castSucc).Triv) : ∃ φ₁ : (a.E i.succ).Triv,
      a.β i ((a.E i.castSucc).restrict φ₂) = (a.E i.succ).restrict φ₁ := by
  obtain ⟨φ₁⟩ : Nonempty (a.E i.succ).Triv := inferInstance
  obtain ⟨g, hg⟩ : ∃ g : LoopGroup k H R, a.β i ((a.E i.castSucc).restrict φ₂) =
    g • (a.E i.succ).restrict φ₁ := ⟨_, (sdiv_smul _ _).symm⟩
  obtain ⟨c, hc⟩ := MonoidHom.mem_range.1 (mem_range_of_forall_localization g fun x => by
    obtain ⟨f, hf, A, _, _, _, φ, a', ha', ⟨e⟩⟩ := ha x
    refine ⟨f, hf, ?_⟩
    obtain ⟨φ₂'⟩ : Nonempty (a'.E i.castSucc).Triv := inferInstance
    obtain ⟨φ₁', h'⟩ := ComplementaryLemmas.exists_restrict_eq_restrict (a'.β i) (fun y => by
      rw [ha' i y, tPow_cocharacter_zero, map_one]) φ₂'
    have h1 := mk_map_eq_of_hom e.hom (h'.trans (one_smul (LoopGroup k H A) _).symm) hg
    obtain ⟨p, hp, q, hq, hpq⟩ := (DoubleCoset.eq _ _ _ _).1 h1
    rw [map_one, mul_one] at hpq
    exact hpq ▸ mul_mem hp hq)
  exact ⟨c • φ₁, by rw [hg, (a.E i.succ).restrict_smul, hc]⟩

end General

section MultiplicativeGroup

open ComplementaryLemmas.MultiplicativeGroup

variable (F : Type) [Field F]

/-- The loop `t^l` of `𝔾_m` over an extension field has order `l`. -/
lemma order_map_tPow {K : Type} [Field K] [Algebra F K] (φ : F →ₐ[F] K) (l : ℤ) :
    (gmPointValue F (LaurentSeries K) (LoopGroup.map F (LaurentPolynomial F) φ
      (AffineGrassmannian.tPow F (LaurentPolynomial F)
        (((splitGm F).cocharacter l).comp (splitGm F).torus))) : LaurentSeries K).order = l := by
  rw [LoopGroup.map, gmPointValue_pointsMap, gmPointValue_tPow]
  refine (congrArg HahnSeries.order (HahnSeries.ext (funext fun m => ?_))).trans
    (HahnSeries.order_single (one_ne_zero (α := K)))
  change φ ((HahnSeries.single l (1 : F)).coeff m) = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs
  · exact map_one φ
  · exact map_zero φ

/-- The arcs of `𝔾_m` over an extension field have order `0`. -/
lemma order_eq_zero_of_mem_range {K : Type} [Field K] [Algebra F K]
    {g : LoopGroup F (LaurentPolynomial F) K}
    (hg : g ∈ (ArcGroup.toLoopGroup F (LaurentPolynomial F) K).range) :
    (gmPointValue F (LaurentSeries K) g : LaurentSeries K).order = 0 := by
  obtain ⟨a, rfl⟩ := hg
  rw [ArcGroup.toLoopGroup, gmPointValue_pointsMap]
  exact (LaurentSeries.order_eq_zero_iff_mem_range _).2 ⟨_, rfl⟩

/-- For `𝔾_m` over a field, the point of the loop `t^l` lies in the Schubert cell of `l'` exactly if
`l = l'`. -/
theorem loopPoint_tPow_mem_twistedSchubertCell_iff (l l' : ℤ) :
    loopPoint (AffineGrassmannian.tPow F (LaurentPolynomial F)
        (((splitGm F).cocharacter l).comp (splitGm F).torus)) ∈
      twistedSchubertCell (splitGm F) rootPairingBase (fun _ => ⟨l', fun i => i.elim⟩) ↔
      l = l' := by
  have key (x : PrimeSpectrum F) := relativePositionAt_of_smul (loopPoint_β
    (AffineGrassmannian.tPow F (LaurentPolynomial F)
      (((splitGm F).cocharacter l).comp (splitGm F).torus)) 0) x
  refine (mem_twistedSchubertCell_iff _).trans ⟨?_, ?_⟩
  · intro h
    have h1 := (key ⊥).symm.trans (h 0 ⊥)
    obtain ⟨p, hp, q, hq, hpq⟩ := (DoubleCoset.eq _ _ _ _).1 h1
    have h2 := congrArg (fun g => (gmPointValue F _ g :
      LaurentSeries (AlgebraicClosure (⊥ : PrimeSpectrum F).asIdeal.ResidueField)).order) hpq
    simp only [map_mul, LaurentSeries.order_units_mul, order_eq_zero_of_mem_range F hp,
      order_eq_zero_of_mem_range F hq, order_map_tPow, map_loopMap, zero_add, add_zero] at h2
    exact h2.symm
  · rintro rfl i x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [key x, map_loopMap]
    exact congrArg (fun v => DoubleCoset.mk _ _ (LoopGroup.map F (LaurentPolynomial F) v _))
      (Subsingleton.elim _ _)

/-- For `𝔾_m` the twisted products of Schubert varieties and of Schubert cells agree: `𝔾_m` has no
coroots. -/
theorem twistedSchubert_splitGm {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (μ : Fin n → {ν : ℤ //
      ∀ j, rootPairingBase.IsPos j → 0 ≤ rootPairing.toLinearMap (rootPairing.root j) ν}) :
    (twistedSchubert (splitGm F) rootPairingBase μ :
        Set (ConvolutionGrassmannian.{0} F (LaurentPolynomial F) n R)) =
      twistedSchubertCell (splitGm F) rootPairingBase μ := by
  refine Set.Subset.antisymm (fun a ha x => ?_) twistedSchubertCell_subset
  obtain ⟨f, hf, A, _, _, hA, φ, a', ha', e⟩ := ha x
  refine ⟨f, hf, A, _, _, hA, φ, a', fun i y => ?_, e⟩
  obtain ⟨ν, -, hν, h⟩ := ha' i y
  have h0 : (splitGm F).positiveCoroots rootPairingBase = ∅ :=
    Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)
  rw [h0, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero] at hν
  rw [h, hν]

open scoped DualNumber in
/-- A point over the dual numbers whose gluing map is the loop `1 + ε t⁻¹` does not lie in the
Schubert variety of `0`, though its relative position is trivial at every point of the spectrum
(`ComplementaryLemmas.relativePositionAt_dualLoop`). -/
theorem notMem_twistedSchubert_of_dualLoop
    {a : ConvolutionGrassmannian.{0} F (LaurentPolynomial F) 1 F[ε]}
    {φ₁ : (a.E (Fin.succ 0)).Triv} {φ₂ : (a.E (Fin.castSucc 0)).Triv}
    (h : a.β 0 ((a.E (Fin.castSucc 0)).restrict φ₂) =
      dualLoop F • (a.E (Fin.succ 0)).restrict φ₁) :
    a ∉ twistedSchubert (splitGm F) rootPairingBase fun _ => ⟨0, fun i => i.elim⟩ := fun ha => by
  obtain ⟨φ, hφ⟩ := exists_restrict_eq_restrict ((twistedSchubert_splitGm F _).le ha) 0 φ₂
  exact dualLoop_smul_ne_restrict F h φ hφ

open scoped DualNumber in
/-- Nor does it lie in the Schubert cell of `0`. -/
theorem notMem_twistedSchubertCell_of_dualLoop
    {a : ConvolutionGrassmannian.{0} F (LaurentPolynomial F) 1 F[ε]}
    {φ₁ : (a.E (Fin.succ 0)).Triv} {φ₂ : (a.E (Fin.castSucc 0)).Triv}
    (h : a.β 0 ((a.E (Fin.castSucc 0)).restrict φ₂) =
      dualLoop F • (a.E (Fin.succ 0)).restrict φ₁) :
    a ∉ twistedSchubertCell (splitGm F) rootPairingBase fun _ => ⟨0, fun i => i.elim⟩ :=
  fun ha => notMem_twistedSchubert_of_dualLoop F h (twistedSchubertCell_subset ha)

end MultiplicativeGroup

end AlgebraicGeometry.ConvolutionGrassmannian

end
