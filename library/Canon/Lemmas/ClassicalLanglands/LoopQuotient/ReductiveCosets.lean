/-
The cosets of loops in a reductive group are the affine Grassmannian.
-/
import Canon.Lemmas.ClassicalLanglands.AffineFpqc
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveFamily
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Surjective
import Canon.Lemmas.ClassicalLanglands.LoopQuotient.LocalLoops
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints
import Canon.Lemmas.LanglandsSatake.Fibre.PolynomialLoop

/-!
# The cosets of loops in a reductive group

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero.
Over every algebra `R` each admissible lattice is the translate of the standard one by a loop, which
can be taken over `R[t, t⁻¹]`: over the field by the Iwasawa decomposition, near a closed point of
an algebra of finite type by the open cell, over such an algebra by gluing, and over any algebra
because the lattices in a band are the points of a projective scheme.  So the presheaf of cosets
`R ↦ G(R((t)))/G(R⟦t⟧)` is the functor of admissible lattices.  It is an ind-projective ind-scheme
and a sheaf, with no need for sheafification: a theorem of Česnavičius, *The affine Grassmannian as
a presheaf quotient*.

## Main results

* `HopfAlgebra.PolynomialLoop.exists_loopLattice`: polynomial loops reach all lattices.
* `HopfAlgebra.IsReductive.isIndProjective_loopCosets`: the cosets are an ind-projective ind-scheme.
* `HopfAlgebra.IsReductive.isSheaf_loopCosets`: the cosets are a sheaf for the fpqc topology.
-/

noncomputable section

open CategoryTheory Opposite PowerSeries LaurentSeries LaurentPolynomial AlgebraicGeometry

universe u w

namespace HopfAlgebra.PolynomialLoop

/-- A series with terms of bounded degree is a Laurent polynomial. -/
theorem exists_laurentSeriesHom_eq (k : Type*) {B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    {r : LaurentSeries B} {m : ℤ} (hr : ∀ d, m < d → r.coeff d = 0) :
    ∃ p, laurentSeriesHom k B p = r := by
  refine ⟨.ofCoeff (Finsupp.onFinset (Finset.Icc r.order m) r.coeff fun d hd => Finset.mem_Icc.2
    ⟨HahnSeries.order_le_of_coeff_ne_zero hd, le_of_not_gt fun h => hd (hr d h)⟩),
    HahnSeries.ext (funext fun d => ?_)⟩
  rw [coeff_laurentSeriesHom]
  rfl

/-- A scheme locally of finite type over a ring is covered by spectra of algebras of finite type. -/
theorem exists_affineChart {k : Type u} [CommRing k] {Z : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType Z.hom] (z : Z.left) :
    ∃ (A : CommAlgCat.{u} k) (c : (algSpec (CommRingCat.of k)).obj (op A) ⟶ Z),
      Algebra.FiniteType k A ∧ IsOpenImmersion c.left ∧ z ∈ Set.range c.left := by
  obtain ⟨U, hU, hz, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
  let ψ := Spec.preimage (hU.isoSpec.inv ≫ U.ι ≫ Z.hom)
  let _ : Algebra k Γ(Z.left, U) := ψ.hom.toAlgebra
  have hA : Algebra.FiniteType k Γ(Z.left, U) := by
    have : LocallyOfFiniteType (Spec.map ψ) := by
      rw [Spec.map_preimage]
      infer_instance
    exact HasRingHomProperty.Spec_iff.1 this
  refine ⟨CommAlgCat.of k Γ(Z.left, U), Over.homMk (hU.isoSpec.inv ≫ U.ι) ?_, hA, ?_, ?_⟩
  · change (hU.isoSpec.inv ≫ U.ι) ≫ Z.hom = Spec.map ψ
    rw [Spec.map_preimage, Category.assoc]
  · change IsOpenImmersion (hU.isoSpec.inv ≫ U.ι)
    infer_instance
  · exact ⟨hU.isoSpec.hom ⟨z, hz⟩, by
      change (hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι) ⟨z, hz⟩ = z
      rw [Iso.hom_inv_id_assoc]
      rfl⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (M : MatrixModel k H)
include hH

/-- Every lattice over the field is the translate of the standard one by a polynomial loop. -/
theorem exists_loopLattice_ground {Λ : Submodule k⟦X⟧ (Fin M.n → k⸨X⸩)} (hΛ : M.IsDiscLattice Λ) :
    ∃ p : Points k H k[T;T⁻¹], Λ = loopLattice M.c p := by
  have := hH.1
  obtain ⟨e, he⟩ := M.exists_loopQuotient_iso
  obtain ⟨g, hg⟩ := loopQuotientPoint_ground_surjective
    (e.inv.app (CommAlgCat.of k k) (ULift.up ⟨Λ, hΛ⟩))
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  obtain ⟨_, ⟨g₀, rfl⟩, η, rfl⟩ :=
    LanglandsSatake.exists_polynomialLoop_mul_arc hH P.toBorelTorus g
  obtain ⟨p, hp⟩ := CellDatum.exists_pointsMap_eq (φ := laurentSeriesHom k k)
    (laurentSeriesHom_injective k) (pointsMap k H (LanglandsSatake.laurentPolynomials k).val g₀)
    fun x => by
      obtain ⟨m, hm⟩ := (g₀.val.ofConv x).2
      exact exists_laurentSeriesHom_eq k hm
  have hΛg : Λ = pointLattice k⟦X⟧ M.c
      (pointsMap k H (LanglandsSatake.laurentPolynomials k).val g₀ *
        ArcGroup.toLoopGroup k H k η).val.ofConv := by
    have h := he (CommAlgCat.of k k) (pointsMap k H (LanglandsSatake.laurentPolynomials k).val g₀ *
      ArcGroup.toLoopGroup k H k η)
    rw [hg] at h
    have h' : e.hom.app (CommAlgCat.of k k) (e.inv.app (CommAlgCat.of k k) (ULift.up ⟨Λ, hΛ⟩)) =
        ULift.up ⟨Λ, hΛ⟩ := ConcreteCategory.congr_hom (e.inv_hom_id_app (CommAlgCat.of k k)) _
    exact congrArg (fun y => y.down.val) (h'.symm.trans h)
  refine ⟨p, hΛg.trans ((pointLattice_eq_iff_leftRel M.isComatrix M.adjoin_eq_top _ _).2 ?_)⟩
  rw [QuotientGroup.leftRel_apply, hp]
  exact ⟨η⁻¹, by rw [map_inv]; group⟩

/-- Every lattice over an algebra of finite type is the translate of the standard one by a
polynomial loop. -/
theorem exists_loopLattice_of_finiteType {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {Λ : Submodule A⟦X⟧ (Fin M.n → A⸨X⸩)} (hΛ : M.IsDiscLattice Λ) :
    ∃ p : Points k H A[T;T⁻¹], Λ = loopLattice M.c p := by
  have := hH.1
  refine exists_loopLattice_of_isMaximal M.isComatrix M.adjoin_eq_top hΛ.1 fun m hm => ?_
  obtain ⟨ε, rfl⟩ := BeilinsonDrinfeldGrassmannian.exists_algHom_ker_eq (k := k) m
  obtain ⟨p₀, h₀⟩ := exists_loopLattice_ground hH M (hΛ.map M ε)
  obtain ⟨f, hf, h⟩ := exists_loopLattice_near M.isComatrix M.adjoin_eq_top M.isIntegral ε hΛ.1 hΛ.2
    p₀ h₀
  exact ⟨f, fun hfm => one_ne_zero (hf.symm.trans (RingHom.mem_ker.1 hfm)), h⟩

/-- **Every lattice is the translate of the standard one by a polynomial loop.** -/
theorem exists_loopLattice {R : Type u} [CommRing R] [Algebra k R]
    {Λ : Submodule R⟦X⟧ (Fin M.n → R⸨X⸩)} (hΛ : M.IsDiscLattice Λ) :
    ∃ p : Points k H R[T;T⁻¹], Λ = loopLattice M.c p := by
  have := hH.1
  obtain ⟨N, hN⟩ := hΛ.1.exists_inBand (X : R⟦X⟧)
  obtain ⟨Z, hZ, ⟨i⟩⟩ := M.exists_bandScheme N
  have : LocallyOfFiniteType Z.hom := by
    have : IsProper Z.hom := (hZ (Over.homMk Z.hom (Category.comp_id _))).isProper
    infer_instance
  let z : ((Scheme.schemePoints (CommRingCat.of k)).obj Z).obj (CommAlgCat.of k R) :=
    i.inv.app (CommAlgCat.of k R) ⟨⟨Λ, hΛ⟩, hN⟩
  refine exists_loopLattice_of_isMaximal M.isComatrix M.adjoin_eq_top hΛ.1 fun m hm => ?_
  obtain ⟨A, c, hA, hc, hmc⟩ := exists_affineChart (Z := Z) (z.left ⟨m, hm.isPrime⟩)
  obtain ⟨V, hV, hV'⟩ := Scheme.exists_open_schemePoints c (CommAlgCat.of k R) z
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hfV⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈ V from (hV _).2 hmc) V.isOpen
  refine ⟨f, hf, fun B _ _ φ hφ => ?_⟩
  obtain ⟨a, ha⟩ := (hV' (CommAlgCat.ofHom φ)).2 (by
    rintro _ ⟨q, rfl⟩
    exact hfV fun h => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hφ))
  let ψ : A ⟶ CommAlgCat.of k B := ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage a).unop
  have hψ : ((Scheme.schemePoints (CommRingCat.of k)).obj Z).map ψ c =
      ((Scheme.schemePoints (CommRingCat.of k)).obj Z).map (CommAlgCat.ofHom φ) z := by
    refine Eq.trans ?_ ha
    change (algSpec (CommRingCat.of k)).map ψ.op ≫ c = a ≫ c
    exact congrArg (· ≫ c) ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage a)
  -- the lattice over the chart
  let ΛA := i.hom.app A c
  have hΛA : mapLattice B⟦X⟧ (mapCoeffAlgHom φ) Λ =
      mapLattice B⟦X⟧ (mapCoeffAlgHom ψ.hom) ΛA.1.1 := by
    have h₁ := i.hom.naturality_apply ψ c
    have h₂ := i.hom.naturality_apply (CommAlgCat.ofHom φ) z
    have h₃ : i.hom.app (CommAlgCat.of k R) z = ⟨⟨Λ, hΛ⟩, hN⟩ :=
      ConcreteCategory.congr_hom (i.inv_hom_id_app (CommAlgCat.of k R)) _
    rw [h₃] at h₂
    exact congrArg (fun Λ' => Λ'.1.1) (h₂.symm.trans ((congrArg _ hψ.symm).trans h₁))
  obtain ⟨p, hp⟩ := exists_loopLattice_of_finiteType hH M ΛA.1.2
  exact ⟨_, hΛA.trans ((congrArg _ hp).trans (mapLattice_loopLattice M.isComatrix ψ.hom p))⟩

end HopfAlgebra.PolynomialLoop

namespace HopfAlgebra.IsReductive

open PolynomialLoop

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
include hH

/-- The cosets of loops in a connected reductive group are the admissible lattices. -/
theorem isIso_cosetToLattice (M : MatrixModel k H) : IsIso M.cosetToLattice := by
  have : ∀ R, IsIso (M.cosetToLattice.app R) := fun R =>
    (isIso_iff_bijective _).2 ⟨M.cosetToLattice_injective R, fun Λ => by
      obtain ⟨p, hp⟩ := exists_loopLattice hH M Λ.2
      exact ⟨AffineGrassmannian.ofLoop k H R (pointsMap k H (laurentSeriesHom k R) p),
        Subtype.ext hp.symm⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- **The cosets of loops in a connected reductive group are an ind-projective ind-scheme.** -/
theorem isIndProjective_loopCosets (p : loopCosetFunctor k H ⋙ uliftFunctor.{w} ⟶
    (Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (𝟙 _)) ⋙ uliftFunctor.{w}) :
    IsIndProjectiveOnAlgebras.{u, w} (k := CommRingCat.of k) p := by
  have := hH.1
  obtain ⟨M⟩ := hH.nonempty_matrixModel
  have := hH.isIso_cosetToLattice M
  let e : M.latticeFunctor ⋙ uliftFunctor.{w} ≅ loopCosetFunctor k H ⋙ uliftFunctor.{w} :=
    Functor.isoWhiskerRight (asIso M.cosetToLattice).symm uliftFunctor.{w}
  obtain ⟨Z, ι, hι, hq⟩ := M.exists_isIndPresentation_latticeFunctor.{u, w} (e.hom ≫ p)
  exact ⟨_, _, inferInstance, Z, _, hι.comp_iso e, fun j => (hq j).imp fun q hq =>
    ⟨hq.1, hq.2.trans (Category.assoc _ _ _).symm⟩⟩

/-- **The cosets of loops in a connected reductive group are a sheaf for the fpqc topology.** -/
theorem isSheaf_loopCosets : Presieve.IsSheaf (affineFpqcTopology (CommRingCat.of k))
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}) := fun _ _ hS => by
  obtain ⟨J, _, _, Z, ι, hι, -⟩ := hH.isIndProjective_loopCosets.{u, u + 1}
    (toGroundPoints (CommRingCat.of k) _)
  obtain ⟨_, _, _, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem_affineFpqcTopology hS
  exact hι.isSheafFor_of_flat_family φ hmem hflat hsurj

end HopfAlgebra.IsReductive

end
