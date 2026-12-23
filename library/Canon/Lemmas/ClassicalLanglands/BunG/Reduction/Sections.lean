/-
Reductions of a bundle on a two-chart curve over algebras are represented by an affine scheme.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.ChartEquations
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.Gluing
import Canon.Lemmas.ClassicalLanglands.BunG.Reduction.TwistSections

/-!
# Reductions of a bundle on a two-chart curve

A bundle over `R` on a two-chart curve is given by idempotents `e₀`, `e₁` over the charts and
matrices `p`, `q` on the overlap with `p q = e₀`, `q p = e₁`. A reduction over an `R`-algebra `S`
is a pair of points of the quotients of the frames over the charts over `S`, with projections
`e₀`, `e₁`, which transport carries to each other on the overlap. In twisted generators these are
pairs of sections of a twist of the structure sheaf on which finitely many equations vanish, so
they are represented by a finitely presented `R`-algebra.

* `ClassicalLanglands.BunG.IsGluedReduction`: the pairs of points.
* `ClassicalLanglands.BunG.exists_reductionSectionsAlgebra`: they are represented.
-/

noncomputable section

open TensorProduct Matrix RightComodule HopfAlgebra HopfAlgebra.FrameRing
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {N N' n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  (e₀ : Matrix (Fin N) (Fin N) (R ⊗[k] C.A₀)) (e₁ : Matrix (Fin N') (Fin N') (R ⊗[k] C.A₁))
  (p : Matrix (Fin N) (Fin N') (R ⊗[k] C.A)) (q : Matrix (Fin N') (Fin N) (R ⊗[k] C.A))

/-- A pair of points over the charts of the reductions of a bundle that transport glues. -/
structure IsGluedReduction {S : Type u} [CommRing S] [Algebra k S] (g : R →ₐ[k] S)
    (φ₀ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S ⊗[k] C.A₀)
    (φ₁ : (FrameRing.isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] S ⊗[k] C.A₁) :
    Prop where
  /-- The projection over the first chart. -/
  proj₀ : ∀ r s, φ₀ (invariantProjection hc r s) =
    Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (e₀ r s)
  /-- The projection over the second chart. -/
  proj₁ : ∀ r s, φ₁ (invariantProjection hc r s) =
    Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (e₁ r s)
  /-- Transport glues. -/
  glue : ∀ h, transportPoint hc hμ htop (p.map (Algebra.TensorProduct.map g (AlgHom.id k C.A)))
      (q.map (Algebra.TensorProduct.map g (AlgHom.id k C.A)))
      (((C.res₀ S).restrictScalars k).comp φ₀) h =
    ((C.res₁ S).restrictScalars k).comp φ₁

/-- Over the overlap the projection of a point over the first chart is `p q`. -/
theorem res₀_proj (hpq : p * q = e₀.map (C.res₀ R)) {S : Type u} [CommRing S] [Algebra k S]
    (g : R →ₐ[k] S)
    {φ₀ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S ⊗[k] C.A₀}
    (h₀ : ∀ r s, φ₀ (invariantProjection hc r s) =
      Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (e₀ r s)) (r s : Fin N) :
    ((C.res₀ S).restrictScalars k).comp φ₀ (invariantProjection hc r s) =
      (p.map (Algebra.TensorProduct.map g (AlgHom.id k C.A)) *
        q.map (Algebra.TensorProduct.map g (AlgHom.id k C.A))) r s := by
  rw [← Matrix.map_mul, hpq, AlgHom.comp_apply, AlgHom.restrictScalars_apply, h₀, C.res₀_map]
  rfl

/-- Gluing is preserved by maps of the parameters. -/
theorem IsGluedReduction.map (hpq : p * q = e₀.map (C.res₀ R)) {S S' : Type u} [CommRing S]
    [Algebra k S] [CommRing S'] [Algebra k S'] {g : R →ₐ[k] S} (f : S →ₐ[k] S')
    {φ₀ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] S ⊗[k] C.A₀}
    {φ₁ : (FrameRing.isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] S ⊗[k] C.A₁}
    (h : IsGluedReduction hc hμ htop e₀ e₁ p q g φ₀ φ₁) :
    IsGluedReduction hc hμ htop e₀ e₁ p q (f.comp g)
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A₀)).comp φ₀)
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A₁)).comp φ₁) := by
  have hm : ∀ {A : Type u} [CommRing A] [Algebra k A] (x : R ⊗[k] A),
      Algebra.TensorProduct.map f (AlgHom.id k A) (Algebra.TensorProduct.map g (AlgHom.id k A) x) =
        Algebra.TensorProduct.map (f.comp g) (AlgHom.id k A) x := fun x ↦ by
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  refine ⟨fun r s ↦ by rw [AlgHom.comp_apply, h.proj₀, hm],
    fun r s ↦ by rw [AlgHom.comp_apply, h.proj₁, hm], fun hp ↦ ?_⟩
  have hres₀ : ((C.res₀ S').restrictScalars k).comp
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A₀)).comp φ₀) =
      (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
        (((C.res₀ S).restrictScalars k).comp φ₀) := AlgHom.ext fun x ↦ C.res₀_map f (φ₀ x)
  have hres₁ : ((C.res₁ S').restrictScalars k).comp
      ((Algebra.TensorProduct.map f (AlgHom.id k C.A₁)).comp φ₁) =
      (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
        (((C.res₁ S).restrictScalars k).comp φ₁) := AlgHom.ext fun x ↦ C.res₁_map f (φ₁ x)
  have hmat : ∀ {α β : Type} (m : Matrix α β (R ⊗[k] C.A)),
      (m.map (Algebra.TensorProduct.map g (AlgHom.id k C.A))).map
        (Algebra.TensorProduct.map f (AlgHom.id k C.A)) =
      m.map (Algebra.TensorProduct.map (f.comp g) (AlgHom.id k C.A)) :=
    fun m ↦ Matrix.ext fun i j ↦ hm (m i j)
  have h' := res₀_proj hc e₀ p q hpq g h.proj₀
  have hφ' : ∀ r s, (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp
      (((C.res₀ S).restrictScalars k).comp φ₀) (invariantProjection hc r s) =
      ((p.map (Algebra.TensorProduct.map g (AlgHom.id k C.A))).map
          (Algebra.TensorProduct.map f (AlgHom.id k C.A)) *
        (q.map (Algebra.TensorProduct.map g (AlgHom.id k C.A))).map
          (Algebra.TensorProduct.map f (AlgHom.id k C.A))) r s := fun r s ↦ by
    rw [AlgHom.comp_apply, h']
    exact map_mul_apply (Algebra.TensorProduct.map f (AlgHom.id k C.A)).toRingHom _ _ r s
  rw [hres₁, ← h.glue h', ← transportPoint_comp hc hμ htop _ _ _ h' _ hφ']
  exact transportPoint_congr hc hμ htop _ _ _ hp (hmat p).symm (hmat q).symm hres₀

/-- The value on a function of a chart point, for a map of parameters. -/
def chartValue {A B S : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing S]
    [Algebra k S] (g : R →ₐ[k] S) (φ : B →ₐ[k] S ⊗[k] A) :
    (R ⊗[k] A) ⊗[k] B →ₐ[k] S ⊗[k] A :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.map g (AlgHom.id k A)) φ
    fun _ _ ↦ Commute.all _ _

/-- `chartValue` is natural. -/
theorem map_chartValue {A B S S' : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (g : R →ₐ[k] S) (h : S →ₐ[k] S')
    (φ : B →ₐ[k] S ⊗[k] A) (w : (R ⊗[k] A) ⊗[k] B) :
    Algebra.TensorProduct.map h (AlgHom.id k A) (chartValue g φ w) =
      chartValue (h.comp g) ((Algebra.TensorProduct.map h (AlgHom.id k A)).comp φ) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x b =>
    simp only [chartValue, Algebra.TensorProduct.lift_tmul, map_mul, AlgHom.comp_apply]
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map h (AlgHom.id k A)),
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]

include hμ htop in
/-- Glued reductions are tuples of functions on the two charts cut out by finitely many equations
and one twisted gluing condition. -/
theorem exists_reductionEquations [Algebra.FiniteType k H] (he₀ : e₀ * e₀ = e₀)
    (he₁ : e₁ * e₁ = e₁) (hpq : p * q = e₀.map (C.res₀ R)) (hqp : q * p = e₁.map (C.res₁ R)) :
    ∃ (r M : ℕ)
      (w₀ : Fin r →
        (R ⊗[k] C.A₀) ⊗[k] (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra)
      (w₁ : Fin r →
        (R ⊗[k] C.A₁) ⊗[k] (FrameRing.isAlgebraCoaction (N := N') hc).invariantSubalgebra)
      (F₀ : Finset (MvPolynomial (Fin r) (R ⊗[k] C.A₀)))
      (F₁ : Finset (MvPolynomial (Fin r) (R ⊗[k] C.A₁))),
      ∀ (S : Type u) [CommRing S] [Algebra k S] (g : R →ₐ[k] S),
        (∀ (z₀ : Fin r → S ⊗[k] C.A₀) (z₁ : Fin r → S ⊗[k] C.A₁),
          ((∀ P ∈ F₀, P.eval₂ (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)).toRingHom z₀ = 0) ∧
            (∀ P ∈ F₁, P.eval₂ (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)).toRingHom z₁ = 0) ∧
            ∀ l, C.res₀ S (z₀ l) = (C.coord S : S ⊗[k] C.A) ^ M * C.res₁ S (z₁ l)) ↔
          ∃ φ₀ φ₁, IsGluedReduction hc hμ htop e₀ e₁ p q g φ₀ φ₁ ∧
            (∀ l, chartValue g φ₀ (w₀ l) = z₀ l) ∧ ∀ l, chartValue g φ₁ (w₁ l) = z₁ l) ∧
        (∀ φ₀ φ₀' : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k]
            S ⊗[k] C.A₀,
          (∀ r s, φ₀ (invariantProjection hc r s) =
            Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (e₀ r s)) →
          (∀ r s, φ₀' (invariantProjection hc r s) =
            Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (e₀ r s)) →
          (∀ l, chartValue g φ₀ (w₀ l) = chartValue g φ₀' (w₀ l)) → φ₀ = φ₀') ∧
        (∀ φ₁ φ₁' : (FrameRing.isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k]
            S ⊗[k] C.A₁,
          (∀ r s, φ₁ (invariantProjection hc r s) =
            Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (e₁ r s)) →
          (∀ r s, φ₁' (invariantProjection hc r s) =
            Algebra.TensorProduct.map g (AlgHom.id k C.A₁) (e₁ r s)) →
          (∀ l, chartValue g φ₁ (w₁ l) = chartValue g φ₁' (w₁ l)) → φ₁ = φ₁') := by
  let : Algebra (R ⊗[k] C.A₀) (R ⊗[k] C.A) := (C.res₀ R).toRingHom.toAlgebra
  let : Algebra (R ⊗[k] C.A₁) (R ⊗[k] C.A) := (C.res₁ R).toRingHom.toAlgebra
  have : IsScalarTower k (R ⊗[k] C.A₀) (R ⊗[k] C.A) :=
    .of_algebraMap_eq fun x ↦ (((C.res₀ R).restrictScalars k).commutes x).symm
  have : IsScalarTower k (R ⊗[k] C.A₁) (R ⊗[k] C.A) :=
    .of_algebraMap_eq fun x ↦ (((C.res₁ R).restrictScalars k).commutes x).symm
  have hts : algebraMap (R ⊗[k] C.A₀) (R ⊗[k] C.A) (1 ⊗ₜ C.t) *
      algebraMap (R ⊗[k] C.A₁) (R ⊗[k] C.A) (1 ⊗ₜ C.s) = 1 := by
    show C.res₀ R (1 ⊗ₜ C.t) * C.res₁ R (1 ⊗ₜ C.s) = 1
    rw [C.res₀_tmul_t, C.res₁_tmul_s, Units.mul_inv]
  obtain ⟨r, M, x₀, x₁, hx₀, hx₁, hglue⟩ := exists_reductionGenerators (C₀ := R ⊗[k] C.A₀)
    (C₁ := R ⊗[k] C.A₁) (C := R ⊗[k] C.A) hc hμ htop he₀ he₁ hpq hqp hts
    (fun x ↦ by
      obtain ⟨m, y, hy⟩ := C.exists_pow_res₀ R x
      refine ⟨m, y, ?_⟩
      show C.res₀ R y = C.res₀ R (1 ⊗ₜ C.t) ^ m * x
      rw [C.res₀_tmul_t]
      exact hy)
    (fun x ↦ by
      obtain ⟨m, y, hy⟩ := C.exists_pow_res₁ R x
      refine ⟨m, y, ?_⟩
      show C.res₁ R y = C.res₁ R (1 ⊗ₜ C.s) ^ m * x
      rw [C.res₁_tmul_s]
      exact hy)
  have := finitePresentation_reductionAlgebra (N := N) hc e₀ hμ
  have := finitePresentation_reductionAlgebra (N := N') hc e₁ hμ
  obtain ⟨w₀, F₀, hw₀, hF₀⟩ := Algebra.EntryAlgebra.exists_chartEquations x₀ hx₀
  obtain ⟨w₁, F₁, hw₁, hF₁⟩ := Algebra.EntryAlgebra.exists_chartEquations x₁ hx₁
  refine ⟨r, M, w₀, w₁, F₀, F₁, fun S _ _ g ↦ ?_⟩
  let : Algebra (R ⊗[k] C.A₀) (S ⊗[k] C.A₀) :=
    (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)).toRingHom.toAlgebra
  let : Algebra (R ⊗[k] C.A₁) (S ⊗[k] C.A₁) :=
    (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)).toRingHom.toAlgebra
  let : Algebra (R ⊗[k] C.A) (S ⊗[k] C.A) :=
    (Algebra.TensorProduct.map g (AlgHom.id k C.A)).toRingHom.toAlgebra
  let : Algebra (R ⊗[k] C.A₀) (S ⊗[k] C.A) :=
    ((C.res₀ S).toRingHom.comp
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₀)).toRingHom).toAlgebra
  let : Algebra (R ⊗[k] C.A₁) (S ⊗[k] C.A) :=
    ((C.res₁ S).toRingHom.comp
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₁)).toRingHom).toAlgebra
  have : IsScalarTower k (R ⊗[k] C.A₀) (S ⊗[k] C.A₀) := .of_algebraMap_eq fun x ↦
    ((Algebra.TensorProduct.map g (AlgHom.id k C.A₀)).commutes x).symm
  have : IsScalarTower k (R ⊗[k] C.A₁) (S ⊗[k] C.A₁) := .of_algebraMap_eq fun x ↦
    ((Algebra.TensorProduct.map g (AlgHom.id k C.A₁)).commutes x).symm
  have : IsScalarTower k (R ⊗[k] C.A) (S ⊗[k] C.A) := .of_algebraMap_eq fun x ↦
    ((Algebra.TensorProduct.map g (AlgHom.id k C.A)).commutes x).symm
  have : IsScalarTower k (R ⊗[k] C.A₀) (S ⊗[k] C.A) := .of_algebraMap_eq fun x ↦
    ((((C.res₀ S).restrictScalars k).comp
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₀))).commutes x).symm
  have : IsScalarTower k (R ⊗[k] C.A₁) (S ⊗[k] C.A) := .of_algebraMap_eq fun x ↦
    ((((C.res₁ S).restrictScalars k).comp
      (Algebra.TensorProduct.map g (AlgHom.id k C.A₁))).commutes x).symm
  have : IsScalarTower (R ⊗[k] C.A₀) (R ⊗[k] C.A) (S ⊗[k] C.A) :=
    .of_algebraMap_eq fun x ↦ C.res₀_map g x
  have : IsScalarTower (R ⊗[k] C.A₁) (R ⊗[k] C.A) (S ⊗[k] C.A) :=
    .of_algebraMap_eq fun x ↦ C.res₁_map g x
  let ρ₀ : S ⊗[k] C.A₀ →ₐ[R ⊗[k] C.A₀] S ⊗[k] C.A :=
    { (C.res₀ S).toRingHom with commutes' := fun _ ↦ rfl }
  let ρ₁ : S ⊗[k] C.A₁ →ₐ[R ⊗[k] C.A₁] S ⊗[k] C.A :=
    { (C.res₁ S).toRingHom with commutes' := fun _ ↦ rfl }
  let pt₀ := Algebra.entryPointsEquiv k (invariantProjection (N := N) hc) e₀ (S ⊗[k] C.A₀)
  let pt₁ := Algebra.entryPointsEquiv k (invariantProjection (N := N') hc) e₁ (S ⊗[k] C.A₁)
  have hval₀ : ∀ (f : ReductionAlgebra hc e₀ →ₐ[R ⊗[k] C.A₀] S ⊗[k] C.A₀) (l : Fin r),
      f (x₀ l) = chartValue g (pt₀ f).1 (w₀ l) := fun f l ↦ by
    rw [← hw₀ l]
    exact Algebra.EntryAlgebra.apply_mk_eq_lift f (w₀ l)
  have hval₁ : ∀ (f : ReductionAlgebra hc e₁ →ₐ[R ⊗[k] C.A₁] S ⊗[k] C.A₁) (l : Fin r),
      f (x₁ l) = chartValue g (pt₁ f).1 (w₁ l) := fun f l ↦ by
    rw [← hw₁ l]
    exact Algebra.EntryAlgebra.apply_mk_eq_lift f (w₁ l)
  have hcoord : algebraMap (R ⊗[k] C.A₀) (S ⊗[k] C.A) (1 ⊗ₜ C.t) = C.coord S := by
    show C.res₀ S (Algebra.TensorProduct.map g (AlgHom.id k C.A₀) (1 ⊗ₜ C.t)) = C.coord S
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, C.res₀_tmul_t]
  have hiff : ∀ f₀ f₁, IsGluedReduction hc hμ htop e₀ e₁ p q g (pt₀ f₀).1 (pt₁ f₁).1 ↔
      ∀ l, C.res₀ S (f₀ (x₀ l)) = (C.coord S : S ⊗[k] C.A) ^ M * C.res₁ S (f₁ (x₁ l)) :=
    fun f₀ f₁ ↦ by
    have h := hglue (S ⊗[k] C.A) (ρ₀.comp f₀) (ρ₁.comp f₁)
    rw [hcoord] at h
    refine Iff.trans ?_ h
    exact ⟨fun hgl ↦ hgl.glue _, fun hgl ↦ ⟨(pt₀ f₀).2, (pt₁ f₁).2, fun _ ↦ hgl⟩⟩
  refine ⟨fun z₀ z₁ ↦ ⟨fun hz ↦ ?_, ?_⟩, fun φ φ' hφ hφ' h ↦ ?_, fun φ φ' hφ hφ' h ↦ ?_⟩
  · obtain ⟨f₀, hf₀⟩ := (hF₀ (S ⊗[k] C.A₀) z₀).1 hz.1
    obtain ⟨f₁, hf₁⟩ := (hF₁ (S ⊗[k] C.A₁) z₁).1 hz.2.1
    exact ⟨(pt₀ f₀).1, (pt₁ f₁).1, (hiff f₀ f₁).2 fun l ↦ by rw [hf₀, hf₁]; exact hz.2.2 l,
      fun l ↦ (hval₀ f₀ l).symm.trans (hf₀ l), fun l ↦ (hval₁ f₁ l).symm.trans (hf₁ l)⟩
  · rintro ⟨φ₀, φ₁, hg, h₀, h₁⟩
    obtain ⟨f₀, rfl⟩ : ∃ f₀, (pt₀ f₀).1 = φ₀ :=
      ⟨pt₀.symm ⟨φ₀, hg.proj₀⟩, by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨f₁, rfl⟩ : ∃ f₁, (pt₁ f₁).1 = φ₁ :=
      ⟨pt₁.symm ⟨φ₁, hg.proj₁⟩, by rw [Equiv.apply_symm_apply]⟩
    refine ⟨(hF₀ (S ⊗[k] C.A₀) z₀).2 ⟨f₀, fun l ↦ (hval₀ f₀ l).trans (h₀ l)⟩,
      (hF₁ (S ⊗[k] C.A₁) z₁).2 ⟨f₁, fun l ↦ (hval₁ f₁ l).trans (h₁ l)⟩, fun l ↦ ?_⟩
    rw [← h₀, ← h₁, ← hval₀, ← hval₁]
    exact (hiff f₀ f₁).1 hg l
  · obtain ⟨f, rfl⟩ : ∃ f, (pt₀ f).1 = φ := ⟨pt₀.symm ⟨φ, hφ⟩, by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨f', rfl⟩ : ∃ f', (pt₀ f').1 = φ' :=
      ⟨pt₀.symm ⟨φ', hφ'⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [show f = f' from AlgHom.ext_of_adjoin_eq_top hx₀ (by
      rintro _ ⟨l, rfl⟩
      rw [hval₀, hval₀, h])]
  · obtain ⟨f, rfl⟩ : ∃ f, (pt₁ f).1 = φ := ⟨pt₁.symm ⟨φ, hφ⟩, by rw [Equiv.apply_symm_apply]⟩
    obtain ⟨f', rfl⟩ : ∃ f', (pt₁ f').1 = φ' :=
      ⟨pt₁.symm ⟨φ', hφ'⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [show f = f' from AlgHom.ext_of_adjoin_eq_top hx₁ (by
      rintro _ ⟨l, rfl⟩
      rw [hval₁, hval₁, h])]

/-- Evaluation of polynomials over a chart commutes with maps of the parameters. -/
theorem map_eval₂ {A S S' : Type u} [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
    [CommRing S'] [Algebra k S'] (g : R →ₐ[k] S) (h : S →ₐ[k] S') {ι : Type*}
    (z : ι → S ⊗[k] A) (P : MvPolynomial ι (R ⊗[k] A)) :
    Algebra.TensorProduct.map h (AlgHom.id k A)
        (P.eval₂ (Algebra.TensorProduct.map g (AlgHom.id k A)).toRingHom z) =
      P.eval₂ (Algebra.TensorProduct.map (h.comp g) (AlgHom.id k A)).toRingHom
        fun i ↦ Algebra.TensorProduct.map h (AlgHom.id k A) (z i) := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    simp only [MvPolynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  | add P Q hP hQ => simp only [MvPolynomial.eval₂_add, map_add, hP, hQ]
  | mul_X P i hP => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hP]

include hμ htop in
/-- The glued reductions of a bundle over the algebras over `R` are represented by a finitely
presented `R`-algebra. -/
theorem exists_reductionSectionsAlgebra [Algebra.FiniteType k H] (he₀ : e₀ * e₀ = e₀)
    (he₁ : e₁ * e₁ = e₁) (hpq : p * q = e₀.map (C.res₀ R)) (hqp : q * p = e₁.map (C.res₁ R)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra R B) (_ : IsScalarTower k R B)
      (ψ₀ : (FrameRing.isAlgebraCoaction (N := N) hc).invariantSubalgebra →ₐ[k] B ⊗[k] C.A₀)
      (ψ₁ : (FrameRing.isAlgebraCoaction (N := N') hc).invariantSubalgebra →ₐ[k] B ⊗[k] C.A₁),
      Algebra.FinitePresentation R B ∧
      IsGluedReduction hc hμ htop e₀ e₁ p q (IsScalarTower.toAlgHom k R B) ψ₀ ψ₁ ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] φ₀ φ₁,
        IsGluedReduction hc hμ htop e₀ e₁ p q (IsScalarTower.toAlgHom k R S) φ₀ φ₁ →
        ∃! f : B →ₐ[R] S,
          (Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k C.A₀)).comp ψ₀ = φ₀ ∧
          (Algebra.TensorProduct.map (f.restrictScalars k) (AlgHom.id k C.A₁)).comp ψ₁ = φ₁ := by
  classical
  obtain ⟨r, M, w₀, w₁, F₀, F₁, hE⟩ :=
    exists_reductionEquations hc hμ htop e₀ e₁ p q he₀ he₁ hpq hqp
  have := C.finite_twistKer M
  let v := Module.finBasis k (C.twistKer M)
  let ν := Fin r × Fin (Module.finrank k (C.twistKer M))
  let P := MvPolynomial ν R
  let ι := IsScalarTower.toAlgHom k R P
  let Z₀ : Fin r → P ⊗[k] C.A₀ := fun l ↦
    ∑ j, MvPolynomial.X (R := R) (l, j) ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).1
  let Z₁ : Fin r → P ⊗[k] C.A₁ := fun l ↦
    ∑ j, MvPolynomial.X (R := R) (l, j) ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).2
  let b₀ := Module.Free.chooseBasis k C.A₀
  let b₁ := Module.Free.chooseBasis k C.A₁
  let co₀ : MvPolynomial (Fin r) (R ⊗[k] C.A₀) → Finset P := fun F ↦
    let cf := (Algebra.TensorProduct.basis P b₀).repr
      (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₀)).toRingHom Z₀)
    cf.support.image cf
  let co₁ : MvPolynomial (Fin r) (R ⊗[k] C.A₁) → Finset P := fun F ↦
    let cf := (Algebra.TensorProduct.basis P b₁).repr
      (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₁)).toRingHom Z₁)
    cf.support.image cf
  let J : Ideal P := Ideal.span (F₀.biUnion co₀ ∪ F₁.biUnion co₁ : Finset P)
  have hmem₀ : ∀ F ∈ F₀, ∀ i, (Algebra.TensorProduct.basis P b₀).repr
      (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₀)).toRingHom Z₀) i ∈ J :=
    fun F hF i ↦ by
    by_cases hi : i ∈ ((Algebra.TensorProduct.basis P b₀).repr
        (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₀)).toRingHom Z₀)).support
    · exact Ideal.subset_span (Finset.mem_union_left _ (Finset.mem_biUnion.2
        ⟨F, hF, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))
    · rw [Finsupp.notMem_support_iff.1 hi]; exact zero_mem J
  have hmem₁ : ∀ F ∈ F₁, ∀ i, (Algebra.TensorProduct.basis P b₁).repr
      (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₁)).toRingHom Z₁) i ∈ J :=
    fun F hF i ↦ by
    by_cases hi : i ∈ ((Algebra.TensorProduct.basis P b₁).repr
        (F.eval₂ (Algebra.TensorProduct.map ι (AlgHom.id k C.A₁)).toRingHom Z₁)).support
    · exact Ideal.subset_span (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨F, hF, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))
    · rw [Finsupp.notMem_support_iff.1 hi]; exact zero_mem J
  let mk : P →ₐ[k] P ⧸ J := Ideal.Quotient.mkₐ k J
  have hmk : mk.comp ι = IsScalarTower.toAlgHom k R (P ⧸ J) := AlgHom.ext fun _ ↦ rfl
  have hvan₀ : ∀ F ∈ F₀, F.eval₂
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R (P ⧸ J))
        (AlgHom.id k C.A₀)).toRingHom
      (fun l ↦ Algebra.TensorProduct.map mk (AlgHom.id k C.A₀) (Z₀ l)) = 0 := fun F hF ↦ by
    rw [← hmk, ← map_eval₂, Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₀]
    exact fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hmem₀ F hF i)
  have hvan₁ : ∀ F ∈ F₁, F.eval₂
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R (P ⧸ J))
        (AlgHom.id k C.A₁)).toRingHom
      (fun l ↦ Algebra.TensorProduct.map mk (AlgHom.id k C.A₁) (Z₁ l)) = 0 := fun F hF ↦ by
    rw [← hmk, ← map_eval₂, Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₁]
    exact fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hmem₁ F hF i)
  have heq : ∀ l, C.res₀ (P ⧸ J) (Algebra.TensorProduct.map mk (AlgHom.id k C.A₀) (Z₀ l)) =
      (C.coord (P ⧸ J) : (P ⧸ J) ⊗[k] C.A) ^ M *
        C.res₁ (P ⧸ J) (Algebra.TensorProduct.map mk (AlgHom.id k C.A₁) (Z₁ l)) := fun l ↦ by
    simp only [Z₀, Z₁, map_sum, Finset.mul_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(C.mem_twistKer.1 (v j).2)]
    simp [TwoChartCurve.coord, Algebra.TensorProduct.tmul_pow]
  obtain ⟨ψ₀, ψ₁, hψ, hψ₀, hψ₁⟩ := ((hE (P ⧸ J) (IsScalarTower.toAlgHom k R (P ⧸ J))).1 _ _).1
    ⟨hvan₀, hvan₁, heq⟩
  refine ⟨P ⧸ J, inferInstance, inferInstance, inferInstance, inferInstance, ψ₀, ψ₁,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Finset.finite_toSet _)), hψ,
    fun S _ _ _ _ φ₀ φ₁ hφ ↦ ?_⟩
  let gS := IsScalarTower.toAlgHom k R S
  obtain ⟨hz, huniq₀, huniq₁⟩ := hE S gS
  obtain ⟨hv₀, hv₁, hv⟩ := (hz (fun l ↦ chartValue gS φ₀ (w₀ l))
    (fun l ↦ chartValue gS φ₁ (w₁ l))).2 ⟨φ₀, φ₁, hφ, fun _ ↦ rfl, fun _ ↦ rfl⟩
  choose a ha hauniq using fun l ↦ C.existsUnique_twistCoeff v _ _ (hv l)
  let g : P →ₐ[R] S := MvPolynomial.aeval fun i ↦ a i.1 i.2
  have hgX : ∀ i : ν, g (MvPolynomial.X i) = a i.1 i.2 := fun i ↦ MvPolynomial.aeval_X _ i
  have hgι : (g.restrictScalars k).comp ι = gS := AlgHom.ext g.commutes
  have hgZ₀ : ∀ l, Algebra.TensorProduct.map (g.restrictScalars k) (AlgHom.id k C.A₀) (Z₀ l) =
      chartValue gS φ₀ (w₀ l) := fun l ↦ by
    rw [← (ha l).1, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (Algebra.TensorProduct.map_tmul ..).trans (congrArg (· ⊗ₜ[k] _) (hgX (l, j)))
  have hgZ₁ : ∀ l, Algebra.TensorProduct.map (g.restrictScalars k) (AlgHom.id k C.A₁) (Z₁ l) =
      chartValue gS φ₁ (w₁ l) := fun l ↦ by
    rw [← (ha l).2, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      (Algebra.TensorProduct.map_tmul ..).trans (congrArg (· ⊗ₜ[k] _) (hgX (l, j)))
  have hJ : J ≤ RingHom.ker g := Ideal.span_le.2 fun x hx ↦ by
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hx
    rcases hx with ⟨F, hF, hx⟩ | ⟨F, hF, hx⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₀ (g.restrictScalars k) _).1 ?_ i
      rw [map_eval₂, hgι, funext hgZ₀]
      exact hv₀ F hF
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Algebra.TensorProduct.map_eq_zero_iff_forall_coeff b₁ (g.restrictScalars k) _).1 ?_ i
      rw [map_eval₂, hgι, funext hgZ₁]
      exact hv₁ F hF
  let f : P ⧸ J →ₐ[R] S := Ideal.Quotient.liftₐ J g hJ
  have hf : (f.restrictScalars k).comp mk = g.restrictScalars k := AlgHom.ext fun _ ↦ rfl
  -- the values of a map on the universal point
  have hpush : ∀ f' : P ⧸ J →ₐ[R] S, ∀ l,
      chartValue gS ((Algebra.TensorProduct.map (f'.restrictScalars k) (AlgHom.id k C.A₀)).comp ψ₀)
          (w₀ l) =
        ∑ j, f' (mk (MvPolynomial.X (l, j))) ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).1 ∧
      chartValue gS ((Algebra.TensorProduct.map (f'.restrictScalars k) (AlgHom.id k C.A₁)).comp ψ₁)
          (w₁ l) =
        ∑ j, f' (mk (MvPolynomial.X (l, j))) ⊗ₜ[k] ((v j : C.A₀ × C.A₁)).2 := fun f' l ↦ by
    have hg' : (f'.restrictScalars k).comp (IsScalarTower.toAlgHom k R (P ⧸ J)) = gS :=
      AlgHom.ext f'.commutes
    constructor
    · rw [← hg', ← map_chartValue, hψ₀]
      simp [Z₀]
    · rw [← hg', ← map_chartValue, hψ₁]
      simp [Z₁]
  have hproj : ∀ f' : P ⧸ J →ₐ[R] S,
      (∀ r s, (Algebra.TensorProduct.map (f'.restrictScalars k) (AlgHom.id k C.A₀)).comp ψ₀
        (invariantProjection hc r s) =
          Algebra.TensorProduct.map gS (AlgHom.id k C.A₀) (e₀ r s)) ∧
      ∀ r s, (Algebra.TensorProduct.map (f'.restrictScalars k) (AlgHom.id k C.A₁)).comp ψ₁
        (invariantProjection hc r s) =
          Algebra.TensorProduct.map gS (AlgHom.id k C.A₁) (e₁ r s) := fun f' ↦ by
    have hg' : (f'.restrictScalars k).comp (IsScalarTower.toAlgHom k R (P ⧸ J)) = gS :=
      AlgHom.ext f'.commutes
    constructor
    · intro i j
      rw [AlgHom.comp_apply, hψ.proj₀, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
        hg', AlgHom.comp_id]
    · intro i j
      rw [AlgHom.comp_apply, hψ.proj₁, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
        hg', AlgHom.comp_id]
  refine ⟨f, ⟨?_, ?_⟩, fun f' hf' ↦ ?_⟩
  · refine huniq₀ _ _ (hproj f).1 hφ.proj₀ fun l ↦ ?_
    rw [(hpush f l).1, ← (ha l).1]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ[k] _) (hgX (l, j))
  · refine huniq₁ _ _ (hproj f).2 hφ.proj₁ fun l ↦ ?_
    rw [(hpush f l).2, ← (ha l).2]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (· ⊗ₜ[k] _) (hgX (l, j))
  · refine AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R J) |>.1
      (MvPolynomial.algHom_ext fun i ↦ ?_)
    have h := hauniq i.1 (fun j ↦ f' (mk (MvPolynomial.X (i.1, j))))
      ⟨by rw [← (hpush f' i.1).1, hf'.1], by rw [← (hpush f' i.1).2, hf'.2]⟩
    exact (congrFun h i.2).trans (hgX i).symm

end ClassicalLanglands.BunG
