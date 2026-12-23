import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Prestack

namespace AlgebraicGeometry

namespace AffineGrassmannian

/-- `Θ` misses the base point `e = G(O)` of `Gr_G`, which belongs to the big cell `Gr^0`.
Catalogue: rt-def-divisor. -/
theorem one_not_mem_thetaDivisor
    (F : Type*) [CommRing F] (A : Type*) [CommRing A] [HopfAlgebra F A] :
    (QuotientGroup.mk 1 : AffineGrassmannian F A F) ∉ thetaDivisor F A :=
  fun hbase => hbase ⟨1, by simp⟩

/-- Take `G = 𝔾_m` over a field `F` and `λ = id`. Then `t^λ G(O) = t G(O)` is a point of `Θ`,
because `t` cannot be written as a constant times a unit of `F[[t]]`.
Catalogue: rt-def-divisor. -/
theorem tPow_id_mem_thetaDivisor
    (F : Type) [Field F] :
    (QuotientGroup.mk
        (tPow F (LaurentPolynomial F)
          (BialgHom.id F (LaurentPolynomial F))) :
        AffineGrassmannian F (LaurentPolynomial F) F) ∈
      thetaDivisor F (LaurentPolynomial F) := by
  -- A unit of `F[t⁻¹]` times a unit of `F[[t]]` is never `t`: compare the coefficients of `t⁰`.
  have noFactor : ∀ (P : Polynomial F) (f : PowerSeries F), IsUnit P → IsUnit f →
      Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F) : LaurentSeries F) P *
          HahnSeries.ofPowerSeries ℤ F f =
        (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) → False := by
    intro P f hP hf heq
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hP
    have hC : algebraMap F (HahnSeries ℤ F) c =
        HahnSeries.ofPowerSeries ℤ F (PowerSeries.C c) := rfl
    rw [Polynomial.aeval_C, hC, ← map_mul] at heq
    have coeffZero : ∀ g : PowerSeries F,
        (HahnSeries.ofPowerSeries ℤ F g).coeff 0 = PowerSeries.coeff 0 g :=
      fun g => HahnSeries.ofPowerSeries_apply_coeff g 0
    have hz : PowerSeries.coeff 0 (PowerSeries.C c * f) = 0 :=
      calc
        PowerSeries.coeff 0 (PowerSeries.C c * f)
            = (HahnSeries.ofPowerSeries ℤ F (PowerSeries.C c * f)).coeff 0 :=
          (coeffZero _).symm
        _ = (HahnSeries.single (1 : ℤ) (1 : F)).coeff 0 :=
          congrArg (fun g : LaurentSeries F => g.coeff 0) heq
        _ = 0 := HahnSeries.coeff_single_of_ne zero_ne_one
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hz
    exact mul_ne_zero hc.ne_zero (PowerSeries.isUnit_constantCoeff _ hf).ne_zero hz
  rintro ⟨ν, hν⟩
  obtain ⟨α, hα⟩ := QuotientGroup.eq.1 hν
  -- The coordinate `T` is a unit, hence so are its images in `F[t⁻¹]` and in `F[[t]]`.
  have unitT : IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial F) :=
    LaurentPolynomial.isUnit_T 1
  have hneg := unitT.map (ν : WithConv (LaurentPolynomial F →ₐ[F] Polynomial F)).ofConv
  have harc := unitT.map (α : WithConv (LaurentPolynomial F →ₐ[F] PowerSeries F)).ofConv
  -- The loop `t^id` sends `T` to `t`.
  have hval : HahnSeries.single (1 : ℤ) (1 : F) =
      LaurentPolynomial.toLaurentSeriesAlgHom F (LaurentPolynomial.T 1) := by
    symm
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T]
    rw [AddMonoidAlgebra.lift_single, Algebra.smul_def]
    rw [map_one, one_mul]
    rfl
  -- Convolution of characters multiplies their values at `T`.
  have hconv : ∀ χ ψ : WithConv (LaurentPolynomial F →ₐ[F] LaurentSeries F),
      (χ * ψ).ofConv (LaurentPolynomial.T 1) =
        χ.ofConv (LaurentPolynomial.T 1) * ψ.ofConv (LaurentPolynomial.T 1) :=
    fun χ ψ => AddMonoidAlgebra.convMul_algHom_single_one χ ψ 1
  have hprod :
      (NegativeLoopGroup.toLoopGroup F _ ν * ArcGroup.toLoopGroup F _ F α :
        LoopGroup F (LaurentPolynomial F) F) =
      tPow F _ (BialgHom.id F _) := by
    rw [hα, mul_inv_cancel_left]
  -- Evaluate the factorisation at `T`.
  have heval := congrArg (fun v : LoopGroup F (LaurentPolynomial F) F =>
    (v : WithConv (LaurentPolynomial F →ₐ[F] LaurentSeries F)).ofConv (LaurentPolynomial.T 1))
    hprod
  simp only [Units.val_mul] at heval
  rw [hconv] at heval
  refine noFactor _ _ hneg harc (Eq.trans ?_ hval.symm)
  exact heval

end AffineGrassmannian

variable {X B : Scheme.{u}} {p : X ⟶ B}
variable {𝒢 : Over X} [GrpObj 𝒢]
variable [IsSeparated p]

/-- The point `e_Ran(y)` is the base point of the fibre of `q_Ran` over `y`: its Ran point is `y`,
and its trivialisation on `T ×_B X − Γ_y` extends to a section of `E⁰` on the whole of `T ×_B X`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem RanGrassmannian.unit_pts
    [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] {T : AffineOver B}
    (y : (ranPoints p).obj (op T)) :
    (RanGrassmannian.unit p 𝒢 y).pts = y ∧ ∃ τ :
        pullback T.hom p ⟶ (RanGrassmannian.unit p 𝒢 y).torsor.tot.left,
      τ ≫ (RanGrassmannian.unit p 𝒢 y).torsor.proj.left =
          𝟙 _ ∧
        (RanGrassmannian.unit p 𝒢 y).triv = (ratDomain y).ι ≫ τ :=
  ⟨rfl, Scheme.Torsor.unitSection 𝒢 (Over.mk (pullback.snd T.hom p)),
    Scheme.Torsor.unitSection_proj 𝒢 _, rfl⟩

/-- Pointwise form of the unit section `e_Ran`: given a bundle with a global section, there is a
point of `Gr_{𝒢,Ran}` with that bundle over any `y ∈ Ran`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem RanGrassmannian.exists_unit
    {T : AffineOver B} (y : (ranPoints p).obj (op T))
    (Q : Scheme.Torsor 𝒢 (Over.mk (pullback.snd T.hom p))) (τ : pullback T.hom p ⟶ Q.tot.left)
    (hτ : τ ≫ Q.proj.left = 𝟙 (pullback T.hom p)) :
    ∃ γ : RanGrassmannian p 𝒢 T, γ.pts = y ∧ γ.torsor = Q :=
  ⟨⟨y, Q, (ratDomain y).ι ≫ τ, by rw [Category.assoc, hτ, Category.comp_id]⟩, rfl, rfl⟩

/-- Effect of `q_Ran` on morphisms: if a morphism of `Gr_{𝒢,Ran}` covers the identity of `T`, its
source and target have the same Ran point, so it stays inside one fibre of `q_Ran`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
theorem RanGrassmannian.Hom.pts_eq_of_base_eq_id
    {T : AffineOver B} {γ δ : RanGrassmannian p 𝒢 T}
    (φ : RanGrassmannian.Hom p 𝒢 γ δ) (hφ : φ.base = 𝟙 T) : γ.pts = δ.pts :=
  calc
    γ.pts = (ranPoints p).map φ.base.op δ.pts := φ.pts_eq.symm
    _ = δ.pts := by rw [hφ, op_id, Functor.map_id_apply]

/-- A morphism of `Gr_{𝒢,Ran}` over `g` induces on total spaces a map covering `g ×_B id`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni,
rt-def-beilinson-drinfeld-grassmannian. -/
theorem RanGrassmannian.Hom.tot_proj
    {T T' : AffineOver B}
    {γ : RanGrassmannian p 𝒢 T'} {δ : RanGrassmannian p 𝒢 T}
    (φ : RanGrassmannian.Hom p 𝒢 γ δ) :
    φ.tot.left ≫ δ.torsor.proj.left =
      γ.torsor.proj.left ≫ ranBaseChange p φ.base := by
  rw [← Over.comp_left, φ.isPullback.w]
  rfl

/-- The projection of `Gr_{𝒢,Ran}` to test objects respects composition, and pulling the Ran point
of the last object back along both maps in turn gives the Ran point of the first.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem RanGrassmannian.Total.pts_comp
    {γ δ ε : RanGrassmannian.Total p 𝒢} (φ : γ ⟶ δ) (ψ : δ ⟶ ε) :
    RanGrassmannian.Hom.base (φ ≫ ψ) =
        RanGrassmannian.Hom.base φ ≫ RanGrassmannian.Hom.base ψ ∧
      (ranPoints p).map (RanGrassmannian.Hom.base φ).op ((ranPoints p).map
        (RanGrassmannian.Hom.base ψ).op ε.pt.pts) = γ.pt.pts := by
  refine ⟨rfl, ?_⟩
  rw [RanGrassmannian.Hom.pts_eq ψ]
  exact RanGrassmannian.Hom.pts_eq φ

open scoped MonObj in
open CartesianMonoidalCategory in
/-- Naturality of `e_Ran`: the morphism `unitMap φ y : e_Ran(φ^*y) → e_Ran(y)` covers `φ`, and it
matches the unit sections of `E⁰_{T'}` and `E⁰_T` along `φ ×_B id`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem RanGrassmannian.unitMap_unitSection
    [Flat 𝒢.hom] [LocallyOfFinitePresentation 𝒢.hom] {T T' : AffineOver B}
    (φ : T' ⟶ T) (y : (ranPoints p).obj (op T)) :
    (RanGrassmannian.unitMap p 𝒢 φ y).base = φ ∧ Scheme.Torsor.unitSection 𝒢
          (Over.mk (pullback.snd T'.hom p)) ≫ (RanGrassmannian.unitMap p 𝒢 φ y).tot.left =
        ranBaseChange p φ ≫
          Scheme.Torsor.unitSection 𝒢 (Over.mk (pullback.snd T.hom p)) := by
  refine ⟨rfl, ?_⟩
  change
    (lift (toUnit _ ≫ η[𝒢]) (𝟙 _) ≫ MonoidalCategory.whiskerLeft 𝒢
        (ranBaseChangeOver p φ)).left =
      (ranBaseChangeOver p φ ≫
        lift (toUnit _ ≫ η[𝒢]) (𝟙 _)).left
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  all_goals simp

/-- The configuration under a point of `Gr(G)_X(2)` is a pair of distinct points.
Catalogue: rt-def-beilinson-drinfeld-grassmannian. -/
theorem ConfGrassmannian.exists_pts_eq_pair
    {T : AffineOver B} (γ : ConfGrassmannian p 𝒢 2 T) :
    ∃ y z, y ≠ z ∧ γ.toRan.pts.1 = {y, z} :=
  Set.ncard_eq_two.1 γ.ncard_pts

/-- In the configuration under a point of `Gr(G)_X(n)`, two members with intersecting graphs
coincide (`X^{(n),rss}`).
Catalogue: rt-def-beilinson-drinfeld-grassmannian. -/
theorem ConfGrassmannian.eq_of_ranGraph_eq
    {m : ℕ} {T : AffineOver B} (γ : ConfGrassmannian p 𝒢 m T)
    {y z : (pointsOver p).obj (op T)}
    (hy : y ∈ γ.toRan.pts.1) (hz : z ∈ γ.toRan.pts.1)
    (t : AffineScheme.forgetToScheme.obj T.left)
    (hyz : ranGraph y t = ranGraph z t) : y = z :=
  Classical.byContradiction fun hne => γ.disjoint y hy z hz hne t hyz

/-- There are no points of `Gr(G)_X(0)`, since configurations are nonempty.
Catalogue: rt-def-beilinson-drinfeld-grassmannian. -/
theorem ConfGrassmannian.isEmpty_zero
    (T : AffineOver B) : IsEmpty (ConfGrassmannian p 𝒢 0 T) :=
  ⟨fun γ => γ.toRan.pts.2.2.ne_empty
    ((Set.ncard_eq_zero γ.toRan.pts.2.1).1 γ.ncard_pts)⟩

/-- A point of `Gr_{X²}` above the diagonal point `(y, y)` has the one-point configuration `{y}` as
its Ran point (so the fibre over the diagonal is a single copy of `Gr`).
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem PowGrassmannian.pts_of_diagonal
    {T : AffineOver B} (r : PowGrassmannian p 𝒢 (Fin 2) T)
    (y : (pointsOver p).obj (op T))
    (hr : r.1.1 = fun _ => y) :
    r.1.2.pts.1 = {y} := by
  rw [← r.2, hr]
  exact Set.range_const

/-- Conversely, each point of `Gr_{𝒢,Ran}` with Ran point `{y}` comes from a point of `Gr_{𝒢,X²}`
at `(y, y)`; the fibre over the diagonal is therefore the full fibre over `{y}`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem PowGrassmannian.exists_diagonal
    {T : AffineOver B} (γ : RanGrassmannian p 𝒢 T)
    (y : (pointsOver p).obj (op T))
    (hγ : γ.pts.1 = {y}) :
    ∃ r : PowGrassmannian p 𝒢 (Fin 2) T, r.1.1 = (fun _ => y) ∧ r.1.2 = γ := by
  refine ⟨⟨(fun _ => y, γ), Subtype.ext ?_⟩, rfl, rfl⟩
  exact Set.range_const.trans hγ.symm

/-- The case `I = {*}`: the fibre product `Gr_{𝒢,X} = X ×_{Ran} Gr_{𝒢,Ran}` is identified with the
points of `Gr_{𝒢,Ran}` whose configuration is a singleton.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
theorem PowGrassmannian.nonempty_equiv_unit
    (T : AffineOver B) :
    Nonempty
      (PowGrassmannian p 𝒢 Unit T ≃ {γ : RanGrassmannian p 𝒢 T // ∃ y, γ.pts.1 = {y}}) := by
  have hs : ∀ r : PowGrassmannian p 𝒢 Unit T, r.1.2.pts.1 = {r.1.1 ()} := by
    intro r
    rw [← r.2]
    exact Set.range_unique
  -- Forgetting the point of `X` is bijective, as a singleton determines its element.
  refine ⟨Equiv.ofBijective (fun r => ⟨r.1.2, r.1.1 (), hs r⟩) ⟨fun q r hqr => ?_, ?_⟩⟩
  · have hg : q.1.2 = r.1.2 := congrArg Subtype.val hqr
    have hpt : q.1.1 () = r.1.1 () :=
      Set.singleton_injective ((hs q).symm.trans
        ((congrArg (fun γ : RanGrassmannian p 𝒢 T => γ.pts.1) hg).trans (hs r)))
    exact Subtype.ext (Prod.ext (funext fun _ => hpt) hg)
  · rintro ⟨γ, y, hy⟩
    exact ⟨⟨(fun _ => y, γ), Subtype.ext (Set.range_const.trans hy.symm)⟩, rfl⟩

omit [IsSeparated p] in
/-- For each point `y` of `w`, the ideal of `Γ_w` is contained in the ideal of the graph of `y`.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
theorem ranGraphIdeal_le_ker
    {T : AffineOver B} (w : (ranPoints p).obj (op T))
    {y : (pointsOver p).obj (op T)} (hy : y ∈ w.1) :
    ranGraphIdeal p w ≤ (ranGraph y).ker :=
  biInf_le _ hy

/-- If `Q` has a global section, then `Q` is trivialised on the formal disc `D̂_w` for every `w`.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
theorem RanGrassmannian.FormalTrivialization.nonempty_of_section
    {T : AffineOver B}
    (Q : Scheme.Torsor 𝒢 (Over.mk (pullback.snd T.hom p)))
    (w : (ranPoints p).obj (op T)) (τ : pullback T.hom p ⟶ Q.tot.left)
    (hτ : τ ≫ Q.proj.left = 𝟙 (pullback T.hom p)) :
    Nonempty
      (RanGrassmannian.FormalTrivialization p 𝒢 Q w) :=
  ⟨{ triv := fun n => (ranGraphIdeal p w ^ n).subschemeι ≫ τ
     triv_proj := fun n => by rw [Category.assoc, hτ, Category.comp_id]
     triv_compat := fun n => by rw [Scheme.IdealSheafData.inclusion_subschemeι_assoc] }⟩

/-- Restricting a trivialisation on `D̂_w` yields a section over the second-order neighbourhood
`V(I_{Γ_w}²)`.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
theorem RanGrassmannian.FormalTrivialization.exists_second_order
    {T : AffineOver B}
    {Q : Scheme.Torsor 𝒢 (Over.mk (pullback.snd T.hom p))}
    {w : (ranPoints p).obj (op T)}
    (θ : RanGrassmannian.FormalTrivialization p 𝒢 Q w) :
    ∃ τ : (ranGraphIdeal p w ^ 2).subscheme ⟶ Q.tot.left,
      τ ≫ Q.proj.left = (ranGraphIdeal p w ^ 2).subschemeι :=
  ⟨θ.triv 2, θ.triv_proj 2⟩

/-- To give a point of `Gr_G^{level_W}` it is enough to have a point of `Gr_{𝒢,Ran}` over some
`x ⊇ f w` and a trivialisation on `D̂_{f w}` alone.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
theorem LevelGrassmannian.exists_mk
    {W : (AffineOver B)ᵒᵖ ⥤ Type u}
    (f : W ⟶ ranPoints p) {T : AffineOver B} (w : W.obj (op T))
    (γ : RanGrassmannian p 𝒢 T) (hw : (f.app (op T) w).1 ⊆ γ.pts.1)
    (θ : RanGrassmannian.FormalTrivialization p 𝒢 γ.torsor
      (f.app (op T) w)) :
    ∃ L : LevelGrassmannian p 𝒢 f T, L.z = w ∧ L.toRan = γ :=
  ⟨⟨w, γ, hw, θ⟩, rfl, rfl⟩

namespace RanDiskData

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
variable {c : CurveCoordinate k A} {D : RanDiskData c} {Y : DAlgCat c}
variable {x : RanPoints (A →ₐ[k] k)} {R' : Type u} [CommRing R'] [Algebra k R']
variable (s : HorizontalLoopStage D Y x R') (R : Type u)
variable [CommRing R] [Algebra k R]

/-- At the stage `Spec 0 = ∅`, the space `Sect_∇(X−x,Y)′` has no points over a non-zero ring `R`.
Catalogue: rt-con-finite-stage-approximation-sect-punctured-section-space. -/
theorem SectPrime.isEmpty [Subsingleton R'] [Nontrivial R] : IsEmpty (SectPrime s R) := by
  constructor
  intro σ
  have h1 := map_one σ.1.1
  rw [Subsingleton.elim (1 : R') 0, map_zero] at h1
  exact zero_ne_one h1

/-- The section underlying a point of `Sect_∇(X−x,Y)′` has its poles exactly along the given `x`.
Catalogue: rt-con-finite-stage-approximation-sect-punctured-section-space. -/
theorem SectPrime.sections_fst (q : SectPrime s R) : q.1.2.1 = ranMap (Algebra.ofId k R) x := by
  have hfst := congrArg Sigma.fst q.2
  exact hfst.symm.trans (s.toLoops_fst R q.1.1)

/-- Forgetting the stage, `Sect_∇(X−x,Y)′ → Sect_∇(X−x,Y)`, is injective on `R`-points, being a
base change of the monomorphism from the stage to the loops.
Catalogue: rt-con-finite-stage-approximation-sect-punctured-section-space. -/
theorem SectPrime.injective_sections :
    Function.Injective (fun σ : SectPrime s R => σ.1.2) := by
  intro a b hab
  have hstage : a.1.1 = b.1.1 := by
    refine s.injective R ?_
    rw [a.2, b.2]
    exact congrArg (D.restrict Y R) hab
  exact Subtype.ext (Prod.ext hstage hab)

end RanDiskData

namespace RanGrassmannianModel

/-- The field `ℚ`, bundled as an object of `CommRingCat`. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure map of the curve `X = 𝔸¹_ℚ` over `Spec ℚ`. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The ring of functions `ℚ[t, t⁻¹]` on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver <| Spec ringQ

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  have hspec : Flat (Spec.map <| CommRingCat.ofHom <|
      algebraMap ℚ (LaurentPolynomial ℚ)) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr (by infer_instance)
  exact hspec

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  have hfp : Algebra.FinitePresentation ℚ (LaurentPolynomial ℚ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hspec : LocallyOfFinitePresentation (Spec.map <| CommRingCat.ofHom <|
      algebraMap ℚ (LaurentPolynomial ℚ)) := by
    rw [LocallyOfFinitePresentation.SpecMap_iff]; exact
      RingHom.finitePresentation_algebraMap.mpr hfp
  exact hspec

/-- `𝔾_m` pulled back to the curve, i.e. the constant group `𝔾_m × 𝔸¹` over `𝔸¹`. -/
abbrev gmA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  exact inferInstance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  exact inferInstance

/-- The base `Spec ℚ` itself, taken as the test object `S`. -/
abbrev testS :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringQ)) (𝟙 (Spec ringQ))

/-- The product `S ×_B X`, a copy of `𝔸¹_ℚ`, as a scheme over `X`. -/
abbrev curveS : Over (Spec ringA1) :=
  Over.mk (pullback.snd testS.hom affineLine)

/-- `E⁰`, the trivial torsor under `𝔾_m` on `S ×_B X`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveS :=
  Scheme.Torsor.trivial gmA1 curveS

/-- A scheme has at most one map to `Spec ℚ`, since a ring receives at most one
homomorphism from `ℚ`. -/
theorem hom_specQ_ext {Z : Scheme.{0}} (a b : Z ⟶ Spec ringQ) : a = b := by
  have hglob : (Scheme.ΓSpecIso ringQ).inv ≫ a.appTop =
      (Scheme.ΓSpecIso ringQ).inv ≫ b.appTop :=
    CommRingCat.hom_ext <| RingHom.ext_rat _ _
  exact ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso ringQ).inv).1 hglob)

/-- The homomorphism `ℚ[x] → ℚ` sending `x` to `q`. -/
abbrev evalAt (a : ℚ) : ringA1 ⟶ ringQ :=
  CommRingCat.ofHom (Polynomial.evalRingHom a)

/-- The rational number `q` regarded as an `S`-point of the curve `X`. -/
def pointAt (a : ℚ) :
    (pointsOver affineLine).obj (op testS) :=
  ⟨Spec.map (evalAt a), hom_specQ_ext _ _⟩

/-- A polynomial `P` viewed as a global function on `S ×_B X`. -/
def fn (g : Polynomial ℚ) : Γ(curveS.left, ⊤) :=
  (pullback.snd testS.hom affineLine).appTop <|
    (Scheme.ΓSpecIso ringA1).inv g

theorem mem_asIdeal_of_not_mem_basicOpen (g : Polynomial ℚ)
    {v : curveS.left} (hv : v ∉ curveS.left.basicOpen (fn g)) :
    g ∈ ((pullback.snd testS.hom affineLine) v).asIdeal := by
  refine Classical.byContradiction fun hg => hv ?_
  rw [fn, ← Scheme.preimage_basicOpen_top]
  rw [basicOpen_eq_of_affine]
  exact hg

theorem mem_range_ranGraph (a : ℚ) {v : curveS.left}
    (hv : Polynomial.X - Polynomial.C a ∈
      ((pullback.snd testS.hom affineLine) v).asIdeal) :
    v ∈ Set.range (ranGraph (pointAt a)) := by
  let pr := pullback.snd testS.hom affineLine
  have hiso : IsIso testS.hom :=
    inferInstanceAs (IsIso (𝟙 (Spec ringQ)))
  -- the projection to `X` is an isomorphism, so points may be compared after applying it
  have hback : ∀ y, (inv pr) (pr y) = y := by
    intro y
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  have hgraph : ranGraph (pointAt a) ≫ pr = Spec.map (evalAt a) := pullback.lift_snd _ _ _
  have hmap : ∀ y, pr (ranGraph (pointAt a) y) = Spec.map (evalAt a) y := fun y => by
    rw [← Scheme.Hom.comp_apply, hgraph]; rfl
  -- the image of `Spec ℚ` is the zero locus of `x − q`
  have himg : pr v ∈ Set.range (Spec.map (evalAt a)) := by
    change pr v ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom a))
    rw [range_comap_of_surjective _ _
      (fun b => ⟨Polynomial.C b, by simp⟩), Polynomial.ker_evalRingHom]
    refine (PrimeSpectrum.mem_zeroLocus (pr v) _).2 ?_
    exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hv)
  obtain ⟨t, ht⟩ := himg
  have hfib : pr (ranGraph (pointAt a) t) = pr v := (hmap t).trans ht
  refine ⟨t, ?_⟩
  rw [← hback v, ← hfib, hback]

/-- `x − q` vanishes at every point of the graph of `q` in `𝔸¹_ℚ`. -/
theorem mem_asIdeal_ranGraph (a : ℚ)
    (t : AffineScheme.forgetToScheme.obj testS.left) :
    Polynomial.X - Polynomial.C a ∈
      ((pullback.snd testS.hom affineLine)
        (ranGraph (pointAt a) t)).asIdeal := by
  have hpt : (pullback.snd testS.hom affineLine) (ranGraph (pointAt a) t) =
      Spec.map (evalAt a) t := by
    have hgraph : ranGraph (pointAt a) ≫ pullback.snd testS.hom affineLine =
        Spec.map (evalAt a) := pullback.lift_snd _ _ _
    rw [← Scheme.Hom.comp_apply, hgraph]; rfl
  rw [hpt]
  change Polynomial.evalRingHom a (Polynomial.X - Polynomial.C a) ∈ t.asIdeal
  simp

/-- The graphs of the points `0` and `1` never meet. -/
theorem ranGraph_zero_ne_one
    (t : AffineScheme.forgetToScheme.obj testS.left) :
    ranGraph (pointAt 0) t ≠ ranGraph (pointAt 1) t := by
  intro heq
  have hx := mem_asIdeal_ranGraph 0 t
  have hx1 := mem_asIdeal_ranGraph 1 t
  rw [heq] at hx
  -- a common point would contain `x` and `x − 1`, hence `1`
  have hone := Ideal.sub_mem _ hx hx1
  simp only [map_zero, sub_zero, map_one, sub_sub_cancel] at hone
  exact (Ideal.ne_top_iff_one _).1
    ((pullback.snd testS.hom affineLine) (ranGraph (pointAt 1) t)).isPrime.ne_top hone

theorem pointAt_zero_ne_one :
    pointAt 0 ≠ pointAt 1 := by
  intro h01
  have hpt : Nonempty (AffineScheme.forgetToScheme.obj testS.left) :=
    (inferInstance : Nonempty (Spec ringQ))
  obtain ⟨t⟩ := hpt
  exact ranGraph_zero_ne_one t (by rw [h01])

/-- The two-element configuration `{0, 1}` as an `S`-point of `Ran(X)`. -/
def ranPair :
    (ranPoints affineLine).obj (op testS) :=
  ⟨{pointAt 0, pointAt 1},
    ⟨Set.toFinite _, Set.insert_nonempty _ _⟩⟩

theorem ratDomain_pair_le :
    ratDomain ranPair ≤ curveS.left.basicOpen
      (fn (Polynomial.X * (Polynomial.X - Polynomial.C 1))) := by
  intro v hv
  by_contra hout
  have hprod := mem_asIdeal_of_not_mem_basicOpen _ hout
  apply hv
  rcases ((pullback.snd testS.hom affineLine) v).isPrime.mem_or_mem hprod with hX | hX1
  · have h0 : v ∈ Set.range (ranGraph (pointAt 0)) :=
      mem_range_ranGraph 0 (by simpa using hX)
    exact subset_closure (Set.mem_biUnion (Set.mem_insert _ _) h0)
  · exact subset_closure
      (Set.mem_biUnion (Set.mem_insert_of_mem _ rfl) (mem_range_ranGraph 1 hX1))

/-- Restricting `f` to an open contained in the locus `f ≠ 0` yields a unit. -/
theorem isUnit_of_le_basicOpen {g : Γ(curveS.left, ⊤)}
    (V : curveS.left.Opens) (hV : V ≤ curveS.left.basicOpen g) :
    IsUnit (V.ι.appTop g) := by
  let Y := V.toScheme
  have hall : Y.basicOpen (V.ι.appTop g) = ⊤ := by
    refine (Scheme.preimage_basicOpen_top V.ι g).symm.trans (eq_top_iff.2 ?_)
    exact (Scheme.Opens.ι_preimage_self V).symm.le.trans
      (Scheme.Hom.preimage_mono _ hV)
  have hmem : ∀ y : Y, y ∈ Y.basicOpen (V.ι.appTop g) := fun y => by
    rw [hall]; trivial
  exact RingedSpace.isUnit_of_isUnit_germ Y.toRingedSpace ⊤ _
    (fun y _ => (Scheme.mem_basicOpen_top Y _ y).1 (hmem y))

/-- A unit `u` on `Y` determines a lift of `ι : Y → 𝔸¹_ℚ` to the total space of `E⁰`. -/
def gmSection {Z : Scheme.{0}} (j : Z ⟶ curveS.left) (v : Γ(Z, ⊤)ˣ) :
    Z ⟶ trivialGm.tot.left :=
  let scalars : ℚ →+* Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso ringQ).inv ≫ (j ≫ curveS.hom ≫ affineLine).appTop).hom
  let coord : ringGm ⟶ Γ(Z, ⊤) := CommRingCat.ofHom (LaurentPolynomial.eval₂ scalars v)
  let toGm : Z ⟶ Spec ringGm := Z.toSpecΓ ≫ Spec.map coord
  let toGrp : Z ⟶ gmA1.left := pullback.lift toGm (j ≫ curveS.hom) (hom_specQ_ext _ _)
  pullback.lift toGrp j (pullback.lift_snd _ _ _)

theorem gmSection_proj {Z : Scheme.{0}} (j : Z ⟶ curveS.left) (v : Γ(Z, ⊤)ˣ) :
    gmSection j v ≫ trivialGm.proj.left = j := by
  change _ ≫ (CartesianMonoidalCategory.snd gmA1 curveS).left = _
  rw [Over.snd_left]
  rw [gmSection, pullback.lift_snd]

/-- MODEL (non-degenerate). With `X = 𝔸¹_ℚ` and `S = Spec ℚ`, the trivial `𝔾_m`-torsor together
with its trivialisation `x(x − 1)` away from `{0, 1}` is a point of `Gr(𝔾_m)_X(2)`. -/
def confGrPointPair :
    ConfGrassmannian affineLine gmA1 2 testS where
  toRan :=
    { pts := ranPair
      torsor := trivialGm
      triv :=
        gmSection (ratDomain ranPair).ι
          (isUnit_of_le_basicOpen _ ratDomain_pair_le).unit
      triv_proj := gmSection_proj _ _ }
  ncard_pts :=
    Set.ncard_pair pointAt_zero_ne_one
  disjoint a ha b hb hab s := by
    have ha' : a = pointAt 0 ∨ a = pointAt 1 := ha
    have hb' : b = pointAt 0 ∨ b = pointAt 1 := hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hab
    · exact ranGraph_zero_ne_one s
    · exact (ranGraph_zero_ne_one s).symm
    · exact absurd rfl hab

instance :
    IsAffine (pullback testS.hom affineLine) := by
  haveI : IsIso testS.hom := inferInstanceAs (IsIso (𝟙 (Spec ringQ)))
  exact IsAffine.of_isIso
    (pullback.snd testS.hom affineLine)

instance :
    IsAffine (AffineScheme.forgetToScheme.obj testS.left) := by
  change IsAffine (Spec ringQ)
  infer_instance

/-- The whole of `𝔸¹_ℚ`, packaged as one of its affine opens. -/
abbrev topAff :
    (pullback testS.hom affineLine).affineOpens :=
  ⟨⊤,
    isAffineOpen_top (pullback testS.hom affineLine)⟩

/-- The one-element configuration `{0}` as an `S`-point of `Ran(X)`. -/
def ranZero :
    (ranPoints affineLine).obj (op testS) :=
  ⟨{pointAt 0},
    ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩⟩

/-- The function `x^n` is a section of `I_{Γ_0}^n`. -/
theorem fn_X_pow_mem (m : ℕ) :
    fn Polynomial.X ^ m ∈
      (ranGraphIdeal affineLine ranZero ^ m).ideal topAff := by
  rw [Scheme.IdealSheafData.ideal_pow]; refine Ideal.pow_mem_pow ?_ m
  rw [ranGraphIdeal,
    Scheme.IdealSheafData.ideal_biInf _ ranZero.2.1]
  simp only [Submodule.mem_iInf, iInf_apply]
  intro b hb
  rw [Set.mem_singleton_iff.1 hb, Scheme.Hom.ker_apply, RingHom.mem_ker]
  have hgraph : ranGraph (pointAt 0) ≫ pullback.snd testS.hom affineLine =
      Spec.map (evalAt 0) := pullback.lift_snd _ _ _
  have hX : evalAt 0 Polynomial.X = 0 := by simp [evalAt]
  -- restricting `x` to the graph amounts to evaluating it at `0`
  change ((pullback.snd testS.hom affineLine).appTop ≫
    (ranGraph (pointAt 0)).appTop) ((Scheme.ΓSpecIso ringA1).inv Polynomial.X) = 0
  rw [← Scheme.Hom.comp_appTop, hgraph, ← CommRingCat.comp_apply]
  erw [← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, hX, map_zero]

/-- Since `x` is nilpotent on `V(I_{Γ_0}^n)`, the function `1 + x` is invertible there. -/
theorem isUnit_subscheme (m : ℕ) :
    IsUnit ((ranGraphIdeal affineLine ranZero ^ m).subschemeι.appTop
      (fn Polynomial.X) + 1) := by
  have hmem := fn_X_pow_mem m
  rw [← Scheme.IdealSheafData.ker_subschemeι_app] at hmem
  exact IsNilpotent.isUnit_add_one
    ⟨m, by rw [← map_pow]; exact RingHom.mem_ker.1 hmem⟩

/-- The complement of `−1` in `𝔸¹_ℚ`, cut out as the non-vanishing locus of `1 + x`. -/
abbrev onePlusOpen :
    curveS.left.Opens :=
  curveS.left.basicOpen <| fn (Polynomial.X + 1)

theorem fn_X_add_one :
    fn (Polynomial.X + 1) = fn Polynomial.X + 1 := by
  simp [fn]

/-- The thickenings `V(I_{Γ_0}^n)` of `0` all avoid the point `−1`. -/
theorem range_subschemeι_le (m : ℕ) :
    Set.range (ranGraphIdeal affineLine ranZero ^ m).subschemeι ⊆ Set.range onePlusOpen.ι := by
  have htop : (ranGraphIdeal affineLine ranZero ^ m).subschemeι ⁻¹ᵁ onePlusOpen = ⊤ := by
    have hpre := Scheme.preimage_basicOpen_top
      (ranGraphIdeal affineLine ranZero ^ m).subschemeι (fn Polynomial.X + 1 : Γ(curveS.left, ⊤))
    rw [map_add, map_one] at hpre
    rw [onePlusOpen, fn_X_add_one]
    exact hpre.trans (Scheme.basicOpen_of_isUnit _ (isUnit_subscheme m))
  rintro _ ⟨w, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hw : w ∈ (ranGraphIdeal affineLine ranZero ^ m).subschemeι ⁻¹ᵁ onePlusOpen := by
    rw [htop]; trivial
  exact hw

/-- The inclusion of `V(I_{Γ_0}^n)`, factored through `𝔸¹_ℚ − {−1}`. -/
def toOnePlusOpen (m : ℕ) :
    (ranGraphIdeal affineLine ranZero ^ m).subscheme ⟶ onePlusOpen.toScheme :=
  IsOpenImmersion.lift onePlusOpen.ι _ (range_subschemeι_le m)

/-- A non-degenerate trivialisation over the formal disc `D̂_0` of the trivial
`𝔾_m`-torsor on `𝔸¹_ℚ`, given on each `V(I_{Γ_0}^n)` by the unit `1 + x`. It differs from the unit
section, and no global section restricts to it because `1 + x` has a zero at `−1`. -/
def formalTrivOnePlusX :
    RanGrassmannian.FormalTrivialization
      affineLine gmA1 trivialGm ranZero where
  triv m := toOnePlusOpen m ≫ gmSection onePlusOpen.ι
    (isUnit_of_le_basicOpen onePlusOpen le_rfl).unit
  triv_proj m := by
    rw [Category.assoc, gmSection_proj]
    rw [toOnePlusOpen, IsOpenImmersion.lift_fac]
  triv_compat m := by
    rw [← Category.assoc]
    congr 1
    -- both maps land in an open subscheme, so compare them inside `𝔸¹_ℚ`
    refine (cancel_mono onePlusOpen.ι).1 ?_
    rw [Category.assoc, toOnePlusOpen, IsOpenImmersion.lift_fac,
      toOnePlusOpen, IsOpenImmersion.lift_fac, Scheme.IdealSheafData.inclusion_subschemeι]

/-- The function `x` has no zeros on the complement of `Γ_0` in `S ×_B X`. -/
theorem ratDomain_zero_le :
    ratDomain ranZero ≤ curveS.left.basicOpen (fn Polynomial.X) := by
  intro v hv
  by_contra hout
  have hX := mem_asIdeal_of_not_mem_basicOpen _ hout
  have h0 : v ∈ Set.range (ranGraph (pointAt 0)) :=
    mem_range_ranGraph 0 (by simpa using hX)
  apply hv
  exact subset_closure (Set.mem_biUnion (Set.mem_singleton _) h0)

/-- MODEL (non-degenerate). For `X = 𝔸¹_ℚ` and `S = Spec ℚ`, the trivial torsor with the
trivialisation `x` away from `0` is a point of `Gr_{𝔾_m,Ran}` over `{0}`; the unit `x` on the
punctured line does not extend to a unit at `0`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def ranGrPointX :
    RanGrassmannian affineLine gmA1 testS where
  pts := ranZero
  torsor := trivialGm
  triv :=
    gmSection (ratDomain ranZero).ι
      (isUnit_of_le_basicOpen _ ratDomain_zero_le).unit
  triv_proj := gmSection_proj _ _

/-- MODEL (non-degenerate). The category `Gr_{𝔾_m,Ran}` for `X = 𝔸¹_ℚ` has the object
`(Spec ℚ, ({0, 1}, E⁰, x(x − 1)))`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def totalPointPair : RanGrassmannian.Total affineLine gmA1 :=
  ⟨testS, confGrPointPair.toRan⟩

/-- For `X = 𝔸¹_ℚ`, `Z = Ran` and `f = id`, the triple
`({0}, ({0}, E⁰, x), 1 + x)` is a point of `Gr_{𝔾_m}^{level_Ran}` over `S = Spec ℚ`.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
def levelGrPointX :
    LevelGrassmannian affineLine gmA1
      (𝟙 (ranPoints affineLine)) testS where
  z := ranZero
  toRan := ranGrPointX
  subset := subset_rfl
  level := formalTrivOnePlusX

section Pullback

open CartesianMonoidalCategory
open MonoidalCategory

/-- The restriction of `φ ×_B id` to the complements of the graphs,
`T' ×_B X − Γ_{φ^*y} → T ×_B X − Γ_y`, read off from `ratRestrict` (here `p` is separated). -/
def ratIncl {T T' : AffineOver B} (φ : T' ⟶ T)
    (y : (ranPoints p).obj (op T)) :
    (ratDomain ((ranPoints p).map φ.op y)).toScheme ⟶
      (ratDomain y).toScheme :=
  (ratRestrict p
    (Over.mk ((ratDomain y).ι ≫ pullback.fst T.hom p ≫ T.hom)) φ
    ⟨y, 𝟙 _, Category.id_comp _⟩).2.1

theorem ratIncl_ι {T T' : AffineOver B} (φ : T' ⟶ T)
    (y : (ranPoints p).obj (op T)) :
    ratIncl φ y ≫ (ratDomain y).ι =
      (ratDomain ((ranPoints p).map φ.op y)).ι ≫ ranBaseChange p φ := by
  change ((ranBaseChange p φ).resLE _ _ _ ≫ 𝟙 _) ≫ _ = _
  rw [Category.assoc, Category.id_comp]
  exact Scheme.Hom.resLE_comp_ι ..

omit [IsSeparated p] in
/-- Let `Z` be a scheme over `X` through `k : Z → Y'`. A section `sec` of `𝒢 ×_X Y` lying
over `φ ∘ k` is then a morphism over `X`. -/
def sectionOver {Y Y' : Over X} (φ : Y' ⟶ Y) {Z : Scheme.{u}} (k : Z ⟶ Y'.left)
    (sec : Z ⟶ (𝒢 ⊗ Y).left) (hsec : sec ≫ (snd 𝒢 Y).left = k ≫ φ.left) :
    Over.mk (k ≫ Y'.hom) ⟶ 𝒢 ⊗ Y :=
  Over.homMk sec (by
    rw [← Over.w (snd 𝒢 Y), ← Category.assoc, hsec, Category.assoc, Over.w φ]
    rfl)

omit [IsSeparated p] in
/-- Given a section `sec` of `𝒢 ×_X Y` over `φ ∘ k`, the section of `𝒢 ×_X Y'` over
`k : Z → Y'` whose image under `𝒢 ◁ φ` is `sec`. -/
def pullSection {Y Y' : Over X} (φ : Y' ⟶ Y) {Z : Scheme.{u}} (k : Z ⟶ Y'.left)
    (sec : Z ⟶ (𝒢 ⊗ Y).left) (hsec : sec ≫ (snd 𝒢 Y).left = k ≫ φ.left) :
    Z ⟶ (𝒢 ⊗ Y').left :=
  (lift (sectionOver φ k sec hsec ≫ fst 𝒢 Y)
    (Over.homMk (U := Over.mk (k ≫ Y'.hom)) (V := Y') k rfl)).left

omit [GrpObj 𝒢] [IsSeparated p] in
theorem pullSection_proj {Y Y' : Over X} (φ : Y' ⟶ Y) {Z : Scheme.{u}} (k : Z ⟶ Y'.left)
    (sec : Z ⟶ (𝒢 ⊗ Y).left) (hsec : sec ≫ (snd 𝒢 Y).left = k ≫ φ.left) :
    pullSection φ k sec hsec ≫ (snd 𝒢 Y').left = k := by
  unfold pullSection
  rw [← Over.comp_left, lift_snd]
  rfl

omit [GrpObj 𝒢] [IsSeparated p] in
theorem pullSection_tot {Y Y' : Over X} (φ : Y' ⟶ Y) {Z : Scheme.{u}} (k : Z ⟶ Y'.left)
    (sec : Z ⟶ (𝒢 ⊗ Y).left) (hsec : sec ≫ (snd 𝒢 Y).left = k ≫ φ.left) :
    pullSection φ k sec hsec ≫ (𝒢 ◁ φ).left = sec := by
  have hsnd : sectionOver φ k sec hsec ≫ snd 𝒢 Y =
      Over.homMk (U := Over.mk (k ≫ Y'.hom)) (V := Y') k rfl ≫ φ :=
    Over.OverMorphism.ext hsec
  have hlift : lift (sectionOver φ k sec hsec ≫ fst 𝒢 Y)
      (Over.homMk (U := Over.mk (k ≫ Y'.hom)) (V := Y') k rfl ≫ φ) =
        sectionOver φ k sec hsec :=
    CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) ((lift_snd _ _).trans hsnd.symm)
  unfold pullSection
  rw [← Over.comp_left, lift_whiskerLeft]
  exact congrArg CommaMorphism.left hlift

omit [GrpObj 𝒢] [IsSeparated p] in
theorem pullSection_comp {Y Y' : Over X} (φ : Y' ⟶ Y) {Z Z' : Scheme.{u}}
    (d : Z' ⟶ Z) (k : Z ⟶ Y'.left) (sec : Z ⟶ (𝒢 ⊗ Y).left)
    (hsec : sec ≫ (snd 𝒢 Y).left = k ≫ φ.left) :
    d ≫ pullSection φ k sec hsec =
      pullSection φ (d ≫ k) (d ≫ sec) (by rw [Category.assoc, hsec, Category.assoc]) := by
  change (Over.homMk (U := Over.mk ((d ≫ k) ≫ Y'.hom))
      (V := Over.mk (k ≫ Y'.hom)) d (Category.assoc _ _ _).symm ≫
        lift _ _).left = _
  rw [comp_lift, ← Category.assoc]
  rfl

variable [Flat 𝒢.hom]
variable [LocallyOfFinitePresentation 𝒢.hom]

/-- A point `(y, E⁰, w)` whose bundle is trivial pulls back along `φ` to `(φ^*y, E⁰, w')`,
where `w'` is the section of `E⁰_{T'}` on `U_{φ^*y}` that lies over `w`. -/
def pullPoint {T T' : AffineOver B} (φ : T' ⟶ T) (y : (ranPoints p).obj (op T))
    (w : (ratDomain y).toScheme ⟶ (𝒢 ⊗ Over.mk (pullback.snd T.hom p)).left)
    (hw : w ≫ (snd 𝒢 (Over.mk (pullback.snd T.hom p))).left = (ratDomain y).ι) :
    RanGrassmannian p 𝒢 T' where
  pts := (ranPoints p).map φ.op y
  torsor := Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd T'.hom p))
  triv := pullSection (ranBaseChangeOver p φ) (ratDomain _).ι (ratIncl φ y ≫ w)
    (by rw [Category.assoc, hw, ratIncl_ι]; rfl)
  triv_proj := pullSection_proj ..

/-- The canonical morphism `pullPoint φ y w → (y, E⁰, w)` lying over `φ`. -/
def pullHom {T T' : AffineOver B} (φ : T' ⟶ T) (y : (ranPoints p).obj (op T))
    (w : (ratDomain y).toScheme ⟶ (𝒢 ⊗ Over.mk (pullback.snd T.hom p)).left)
    (hw : w ≫ (snd 𝒢 (Over.mk (pullback.snd T.hom p))).left = (ratDomain y).ι) :
    RanGrassmannian.Hom p 𝒢 (pullPoint φ y w hw)
      ⟨y, Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd T.hom p)), w, hw⟩ where
  base := φ
  tot := 𝒢 ◁ ranBaseChangeOver p φ
  isModHom := (RanGrassmannian.unitMap p 𝒢 φ y).isModHom
  isPullback := (RanGrassmannian.unitMap p 𝒢 φ y).isPullback
  pts_eq := rfl
  triv_comp := ⟨ratIncl φ y, ratIncl_ι φ y, pullSection_tot ..⟩

omit [LocallyOfFinitePresentation 𝒢.hom] [Flat 𝒢.hom]
  [IsSeparated p] [GrpObj 𝒢] in
theorem ranGraph_map {T T' : AffineOver B} (φ : T' ⟶ T)
    (b : (pointsOver p).obj (op T)) :
    ranGraph ((pointsOver p).map φ.op b) ≫ ranBaseChange p φ =
      AffineScheme.forgetToScheme.map φ.left ≫ ranGraph b := by
  refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc, Category.assoc, ranGraph, ranGraph]
  · rw [pullback.lift_fst, ranBaseChange, pullback.lift_fst, ← Category.assoc,
      pullback.lift_fst, Category.id_comp, Category.comp_id]
  · rw [pullback.lift_snd, ranBaseChange, pullback.lift_snd, ← Category.assoc,
      pullback.lift_snd, Category.comp_id]
    rfl

omit [LocallyOfFinitePresentation 𝒢.hom] [Flat 𝒢.hom]
  [IsSeparated p] [GrpObj 𝒢] in
theorem ranGraphIdeal_pow_le_map {T T' : AffineOver B} (φ : T' ⟶ T)
    (c : (ranPoints p).obj (op T)) (m : ℕ) [IsAffineHom (ranBaseChange p φ)] :
    ranGraphIdeal p c ^ m ≤
      (ranGraphIdeal p ((ranPoints p).map φ.op c) ^ m).map (ranBaseChange p φ) := by
  -- the case of exponent one, checked on each graph separately
  have hone : ranGraphIdeal p c ≤
      (ranGraphIdeal p ((ranPoints p).map φ.op c)).map (ranBaseChange p φ) := by
    rw [Scheme.IdealSheafData.le_map_iff_comap_le]
    rw [ranGraphIdeal]
    refine le_iInf₂ fun q hq => ?_
    rcases hq with ⟨b, hb, rfl⟩
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
    rw [Scheme.IdealSheafData.map_ker, ranGraph_map]
    rw [Scheme.Hom.ker_comp]
    refine (iInf₂_le b hb).trans ?_
    have hmono := (Scheme.IdealSheafData.map_gc (ranGraph b)).monotone_u
    rw [← Scheme.IdealSheafData.map_bot]; exact hmono bot_le
  -- powers are then compared on affine opens
  refine Scheme.IdealSheafData.le_def.2 fun U => ?_
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]; simp only [Pi.pow_apply,
    Scheme.IdealSheafData.ideal_pow]
  have hU := Scheme.IdealSheafData.le_def.1 hone U
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hU
  refine (Ideal.pow_right_mono hU m).trans ?_
  exact Ideal.le_comap_pow _ m

omit [LocallyOfFinitePresentation 𝒢.hom] [Flat 𝒢.hom]
  [IsSeparated p] [GrpObj 𝒢] in
/-- The map `V(I_{Γ_{φ^*c}}^m) → V(I_{Γ_c}^m)` induced by `φ ×_B id`. -/
def subMap {T T' : AffineOver B} (φ : T' ⟶ T) (c : (ranPoints p).obj (op T))
    (m : ℕ) [IsAffineHom (ranBaseChange p φ)] :
    (ranGraphIdeal p ((ranPoints p).map φ.op c) ^ m).subscheme ⟶
      (ranGraphIdeal p c ^ m).subscheme :=
  Scheme.IdealSheafData.subschemeMap _ _ _ (ranGraphIdeal_pow_le_map φ c m)

omit [LocallyOfFinitePresentation 𝒢.hom] [Flat 𝒢.hom]
  [IsSeparated p] [GrpObj 𝒢] in
theorem subMap_ι {T T' : AffineOver B} (φ : T' ⟶ T) (c : (ranPoints p).obj (op T))
    (m : ℕ) [IsAffineHom (ranBaseChange p φ)] :
    subMap φ c m ≫ (ranGraphIdeal p c ^ m).subschemeι =
      (ranGraphIdeal p ((ranPoints p).map φ.op c) ^ m).subschemeι ≫ ranBaseChange p φ := by
  unfold subMap
  exact Scheme.IdealSheafData.subschemeMap_subschemeι ..

/-- A formal trivialisation at `c` of the trivial bundle, pulled back along `φ` to one
at `φ^*c`. -/
def pullFormal {T T' : AffineOver B} (φ : T' ⟶ T) (c : (ranPoints p).obj (op T))
    [IsAffineHom (ranBaseChange p φ)]
    (lv : RanGrassmannian.FormalTrivialization p 𝒢
      (Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd T.hom p))) c) :
    RanGrassmannian.FormalTrivialization p 𝒢
      (Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd T'.hom p))) ((ranPoints p).map φ.op c) where
  triv m := pullSection (ranBaseChangeOver p φ) (ranGraphIdeal p _ ^ m).subschemeι
    (subMap φ c m ≫ lv.triv m)
    ((Category.assoc _ _ _).trans ((congrArg (subMap φ c m ≫ ·) (lv.triv_proj m)).trans
      (subMap_ι φ c m)))
  triv_proj m := pullSection_proj ..
  triv_compat m := by
    -- the maps `subMap` commute with the transition maps between thickenings
    have hsq : ∀ (le₁ : ranGraphIdeal p ((ranPoints p).map φ.op c) ^ (m + 1) ≤
          ranGraphIdeal p ((ranPoints p).map φ.op c) ^ m)
        (le₂ : ranGraphIdeal p c ^ (m + 1) ≤ ranGraphIdeal p c ^ m),
        Scheme.IdealSheafData.inclusion le₁ ≫ subMap φ c (m + 1) =
          subMap φ c m ≫ Scheme.IdealSheafData.inclusion le₂ := by
      intro le₁ le₂
      refine (cancel_mono (ranGraphIdeal p c ^ (m + 1)).subschemeι).1 ?_
      simp only [Scheme.IdealSheafData.inclusion_subschemeι_assoc, subMap_ι,
        Scheme.IdealSheafData.inclusion_subschemeι, Category.assoc]
    refine (pullSection_comp ..).trans ?_
    congr 1
    · exact Scheme.IdealSheafData.inclusion_subschemeι ..
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ lv.triv (m + 1))
        (hsq _ (Scheme.IdealSheafData.le_def.2 fun U =>
          Ideal.pow_le_pow_right (Nat.le_succ m)))).trans
        ((Category.assoc _ _ _).trans (congrArg (subMap φ c m ≫ ·) (lv.triv_compat m))))

end Pullback

/-- The test object `S' = Spec ℚ[u]` over the base `B = Spec ℚ`. -/
abbrev testS' :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringA1))
    affineLine

/-- The morphism of test objects `g : Spec ℚ[u] → Spec ℚ` given by the structure map; it
is not an identity. -/
def baseMap : testS' ⟶ testS :=
  CostructuredArrow.homMk
    (AffineScheme.Spec.map
      (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))).op)
    (hom_specQ_ext _ _)

instance :
    IsAffine (AffineScheme.forgetToScheme.obj testS'.left) := by
  change IsAffine (Spec ringA1)
  infer_instance

instance :
    IsAffineHom (ranBaseChange affineLine baseMap) :=
  isAffineHom_of_isAffine _

/-- A non-degenerate morphism in `Gr_{𝔾_m,Ran}` whose base `g : Spec ℚ[u] → Spec ℚ` is
not an identity: `𝒢 ◁ (g ×_B id)` sends the pullback `(g^*{0, 1}, E⁰, x(x − 1))` to
`({0, 1}, E⁰, x(x − 1))`.
Catalogue: rt-con-beilinson-drinfeld-grassmannian-fiber-product-ran-grassmanni. -/
def homPointPair :
    RanGrassmannian.Hom affineLine gmA1 (pullPoint baseMap ranPair
        confGrPointPair.toRan.triv confGrPointPair.toRan.triv_proj)
      confGrPointPair.toRan :=
  pullHom baseMap ranPair _ _

/-- The point of `Gr_{𝔾_m}^{level_Ran}` over `S' = Spec ℚ[u]` obtained by pulling back
`({0}, ({0}, E⁰, x), 1 + x)`. -/
def levelGrPullback :
    LevelGrassmannian affineLine gmA1
      (𝟙 (ranPoints affineLine)) testS' where
  z :=
    (ranPoints affineLine).map baseMap.op ranZero
  toRan :=
    pullPoint baseMap ranZero
      ranGrPointX.triv ranGrPointX.triv_proj
  subset := subset_rfl
  level :=
    pullFormal baseMap ranZero formalTrivOnePlusX

/-- MODEL (non-degenerate). A morphism in `Gr_{𝔾_m}^{level_Ran}` whose base
`g : Spec ℚ[u] → Spec ℚ` is not an identity: it goes from the pullback of
`({0}, ({0}, E⁰, x), 1 + x)` to that point, and for each `n` it comes with the map
`V(I_{Γ_{g^*0}}^n) → V(I_{Γ_0}^n)`.
Catalogue: rt-con-level-structure-grassmannian-factorization-module-space-gr-g. -/
def levelHomPointX :
    LevelGrassmannian.Hom affineLine gmA1
      levelGrPullback levelGrPointX where
  toHom :=
    pullHom baseMap ranZero
      ranGrPointX.triv ranGrPointX.triv_proj
  z_comp := rfl
  level_comp m := ⟨subMap baseMap ranZero m, subMap_ι .., pullSection_tot ..⟩

end RanGrassmannianModel

end AlgebraicGeometry
