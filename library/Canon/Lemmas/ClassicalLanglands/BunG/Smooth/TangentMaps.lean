/-
The linear maps between frames at first order, point derivations and classes of deformations.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.FiniteType

/-!
# Linear maps on the tangent space of the parameters of a universal framed family

Let a point of the parameters `F.B i` of a universal framed family correspond to the family `T₀`
over `k` and let `T₁` be the trivial deformation of `T₀` over `k ⊕ k`.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_framesOfTrivialisation`: the matrices of the
  trivialisations of `T₁` depend linearly on them.
* `ClassicalLanglands.BunG.UniversalFrames.exists_derivationOfFrames`: the point derivations of
  the twists of the frame of `T₁` depend linearly on the matrices.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_classOfDerivation`: the classes of the
  pullbacks of a family depend linearly on the derivation.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- The point derivations of an algebra of finite type form a finite-dimensional space. -/
theorem Derivation.finite_of_finiteType {k B : Type*} [Field k] [CommRing B] [Algebra k B]
    [Algebra B k] [IsScalarTower k B k] [Algebra.FiniteType k B] :
    Module.Finite k (Derivation k B k) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := B)
  let φ : Derivation k B k →ₗ[k] ↥s → k :=
    { toFun := fun D x ↦ D x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective φ fun D D' h ↦
    Derivation.ext_of_adjoin_eq_top _ hs fun x hx ↦ ?_
  have h' : ∀ y : ↥s, φ D y = φ D' y := fun y ↦ congrFun h y
  exact h' ⟨x, hx⟩

namespace ClassicalLanglands.BunG

namespace TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} {T₀ : TwoChartTorsor H C k}
  {T₁ : TwoChartTorsor H C (TrivSqZeroExt k k)} {v₀ : Fin a → T₀.P₀.rows c × T₀.P₁.rows c}

/-- A map over `k ⊕ l` carries the twists of a trivialisation to those of the image. -/
theorem mapPair_map_twistFrame {W W' : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W'] [IsCentralScalar k W']
    {l : W →ₗ[k] W'} {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    {T' : TwoChartTorsor H C (TrivSqZeroExt k W')} (g : Hom (TrivSqZeroExt.map l) T T')
    {f : k →ₐ[k] TrivSqZeroExt k W} {f' : k →ₐ[k] TrivSqZeroExt k W'} {s : Hom f T₀ T}
    {s' : Hom f' T₀ T'} (hg : (g.comp s).maps = s'.maps) {p : ℕ} (Z : Matrix (Fin p) (Fin p) W)
    (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c) :
    g.mapPair ∘ T.twistFrame c (oneAddInr k Z).1 (s.mapPair ∘ x) =
      T'.twistFrame c (oneAddInr k (Z.map l)).1 (s'.mapPair ∘ x) := by
  rw [g.mapPair_twistFrame, map_oneAddInr, Hom.mapPair_comp_eq hg]

/-- Composing an automorphism with a twist adds the matrices. -/
theorem twistFrame_add_of_comp {s s' s'' : Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁}
    {s₁ : Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁}
    (g : Hom (AlgHom.id k (TrivSqZeroExt k k)) T₁ T₁) (hg : (g.comp s₁).maps = s.maps)
    (hg' : (g.comp s').maps = s''.maps) {p : ℕ} (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c)
    (A A' : Matrix (Fin p) (Fin p) k)
    (hA : T₁.twistFrame c (oneAddInr k A).1 (s₁.mapPair ∘ x) = s.mapPair ∘ x)
    (hA' : T₁.twistFrame c (oneAddInr k A').1 (s₁.mapPair ∘ x) = s'.mapPair ∘ x) :
    T₁.twistFrame c (oneAddInr k (A + A')).1 (s₁.mapPair ∘ x) = s''.mapPair ∘ x := by
  have h₁ := congrArg (g.mapPair ∘ ·) hA'
  simp only [g.mapPair_twistFrame, AlgHom.coe_id, Matrix.map_id, Hom.mapPair_comp_eq hg,
    Hom.mapPair_comp_eq hg'] at h₁
  rwa [← hA, twistFrame_twistFrame, ← Units.val_mul, oneAddInr_mul, add_comm] at h₁

variable (k a) in
/-- The linear forms on the space of coordinates of a matrix given by the matrices. -/
theorem exists_coordinateForm :
    ∃ (Xu : Matrix (Fin a) (Fin a) (Fin a × Fin a → k))
      (l : Matrix (Fin a) (Fin a) k →ₗ[k] (Fin a × Fin a → k) →ₗ[k] k),
      ∀ X, Xu.map (l X) = X := by
  classical
  refine ⟨Matrix.of fun i j ↦ Pi.single (i, j) 1,
    { toFun := fun X ↦ Fintype.linearCombination k fun p ↦ X p.1 p.2
      map_add' := fun X Y ↦ LinearMap.ext fun f ↦ by
        simp [Fintype.linearCombination_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t X ↦ LinearMap.ext fun f ↦ by
        simp [Fintype.linearCombination_apply, Finset.mul_sum, mul_left_comm] }, fun X ↦ ?_⟩
  ext i j
  exact (Fintype.linearCombination_apply_single k _ _ _).trans (one_smul k _)

/-- The matrices of the trivialisations of the trivial first-order deformation, on frames,
depend linearly on them. -/
theorem exists_framesOfTrivialisation {S : Type u} [AddCommGroup S] [Module k S]
    (hc : FDComod.IsComatrix (k := k) c) (hT₀ : Function.Surjective (T₀.cech c m))
    (hv₀ : T₀.IsFrame c m v₀) (r₁ : Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀)
    (e : S → Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    (he : ∀ σ, (r₁.comp (e σ)).maps = (Hom.id T₀).maps)
    (he_add : ∀ (σ σ' : S) (g : Hom (AlgHom.id k (TrivSqZeroExt k k)) T₁ T₁),
      (g.comp (e 0)).maps = (e σ).maps → (g.comp (e σ')).maps = (e (σ + σ')).maps)
    (he_smul : ∀ (t : k) (σ : S)
      (μ : Hom (TrivSqZeroExt.map (t • LinearMap.id : k →ₗ[k] k)) T₁ T₁),
      (μ.comp (e 0)).maps = (e 0).maps → (μ.comp (e σ)).maps = (e (t • σ)).maps) :
    ∃ L : S →ₗ[k] Matrix (Fin a) (Fin a) k, ∀ σ X, L σ = X ↔
      T₁.twistFrame c (oneAddInr k X).1 ((e 0).mapPair ∘ v₀) = (e σ).mapPair ∘ v₀ := by
  have back : ∀ σ {p : ℕ} (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c),
      r₁.mapPair ∘ (e σ).mapPair ∘ x = x := fun σ p x ↦ by
    rw [Hom.mapPair_comp_eq (he σ), Hom.mapPair_id]
  choose X hX hXu using fun σ ↦ existsUnique_oneAddInr hc r₁ (e 0) (he 0) hT₀ hv₀
    ((e σ).isFrame hc hT₀ hv₀) (back σ v₀)
  have add : ∀ σ σ' {p : ℕ} (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c)
      (A A' : Matrix (Fin p) (Fin p) k),
      T₁.twistFrame c (oneAddInr k A).1 ((e 0).mapPair ∘ x) = (e σ).mapPair ∘ x →
      T₁.twistFrame c (oneAddInr k A').1 ((e 0).mapPair ∘ x) = (e σ').mapPair ∘ x →
      T₁.twistFrame c (oneAddInr k (A + A')).1 ((e 0).mapPair ∘ x) =
        (e (σ + σ')).mapPair ∘ x := by
    intro σ σ' p x A A' hA hA'
    obtain ⟨g, hg⟩ :=
      (e 0).exists_factor (χ := AlgHom.id k (TrivSqZeroExt k k)) (AlgHom.id_comp _).symm (e σ)
    exact twistFrame_add_of_comp g hg (he_add σ σ' g hg) x A A' hA hA'
  have smul : ∀ (t : k) σ {p : ℕ} (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c)
      (A : Matrix (Fin p) (Fin p) k),
      T₁.twistFrame c (oneAddInr k A).1 ((e 0).mapPair ∘ x) = (e σ).mapPair ∘ x →
      T₁.twistFrame c (oneAddInr k (t • A)).1 ((e 0).mapPair ∘ x) =
        (e (t • σ)).mapPair ∘ x := by
    intro t σ p x A hA
    obtain ⟨μ, hμ⟩ := (e 0).exists_factor
      (χ := TrivSqZeroExt.map (t • LinearMap.id : k →ₗ[k] k))
      (AlgHom.ext fun x ↦ by simp) (e 0)
    have htA : A.map ⇑(t • LinearMap.id : k →ₗ[k] k) = t • A := Matrix.ext fun i j ↦ by simp
    have h₁ := congrArg (μ.mapPair ∘ ·) hA
    simp only [mapPair_map_twistFrame μ hμ, htA, Hom.mapPair_comp_eq (he_smul t σ μ hμ)] at h₁
    exact h₁
  refine ⟨
    { toFun := X
      map_add' := fun σ σ' ↦ (hXu _ _ (add σ σ' v₀ _ _ (hX σ) (hX σ'))).symm
      map_smul' := fun t σ ↦ (hXu _ _ (smul t σ v₀ _ (hX σ))).symm },
    fun σ Z ↦ ⟨?_, fun h ↦ (hXu σ _ h).symm⟩⟩
  rintro rfl
  exact hX σ

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B k] [IsScalarTower k B k]
  {U : TwoChartTorsor H C B}

/-- The pointed derivation of a map to `k ⊕ W` followed by a linear form. -/
theorem leibniz_comp_snd {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] {ψ : B →ₐ[k] TrivSqZeroExt k W}
    (hψ : (TrivSqZeroExt.fstHom k k W).comp ψ = IsScalarTower.toAlgHom k B k) (l : W →ₗ[k] k)
    (x y : B) :
    l (ψ (x * y)).snd = x • l (ψ y).snd + y • l (ψ x).snd := by
  rw [snd_map_mul (fun z ↦ DFunLike.congr_fun hψ z), map_add, map_smul, map_smul,
    Algebra.smul_def x, Algebra.smul_def y]
  rfl

/-- A map to `k ⊕ W` over the point gives point derivations linearly in the forms on `W`. -/
theorem exists_derivationFamily {W M : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] [AddCommGroup M] [Module k M] {ψ : B →ₐ[k] TrivSqZeroExt k W}
    (hψ : (TrivSqZeroExt.fstHom k k W).comp ψ = IsScalarTower.toAlgHom k B k)
    (l : M →ₗ[k] W →ₗ[k] k) :
    ∃ ρ : M →ₗ[k] Derivation k B k, ∀ X x, ρ X x = l X (ψ x).snd :=
  let δ : B →ₗ[k] W := (TrivSqZeroExt.sndHom k W).restrictScalars k ∘ₗ ψ.toLinearMap
  ⟨{ toFun := fun X ↦ Derivation.mk' (l X ∘ₗ δ) fun x y ↦ leibniz_comp_snd hψ (l X) x y
     map_add' := fun X Y ↦ Derivation.ext fun x ↦
      show l (X + Y) (δ x) = l X (δ x) + l Y (δ x) by rw [map_add, LinearMap.add_apply]
     map_smul' := fun t X ↦ Derivation.ext fun x ↦
      show l (t • X) (δ x) = t • l X (δ x) by rw [map_smul, LinearMap.smul_apply] },
    fun _ _ ↦ rfl⟩

omit [Algebra B k] [IsScalarTower k B k] in
/-- A map over `k ⊕ l` composed after a pullback with twisted frames twists by the image. -/
theorem mapPair_comp_twistFrame {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] {l : W →ₗ[k] k} {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    {ψ : B →ₐ[k] TrivSqZeroExt k W} (hu : Hom ψ U T) (g : Hom (TrivSqZeroExt.map l) T T₁)
    {s : Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T}
    {s₁ : Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁} (hg : (g.comp s).maps = s₁.maps) {p : ℕ}
    (Z : Matrix (Fin p) (Fin p) W) {x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c}
    {y : Fin p → U.P₀.rows c × U.P₁.rows c}
    (hy : hu.mapPair ∘ y = T.twistFrame c (oneAddInr k Z).1 (s.mapPair ∘ x)) :
    (g.comp hu).mapPair ∘ y =
      T₁.twistFrame c (oneAddInr k (Z.map l)).1 (s₁.mapPair ∘ x) := by
  rw [← Hom.mapPair_comp_eq (e := g.comp hu) rfl, hy, mapPair_map_twistFrame g hg]

/-- A map to a trivialised deformation with twisted frames pushes forward along a form on `W`. -/
theorem exists_push_twistFrame {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] (l : W →ₗ[k] k) {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    {ψ : B →ₐ[k] TrivSqZeroExt k W}
    (hψ : (TrivSqZeroExt.fstHom k k W).comp ψ = IsScalarTower.toAlgHom k B k)
    {h₀ : Hom (IsScalarTower.toAlgHom k B k) U T₀} (hu : Hom ψ U T)
    (r : Hom (TrivSqZeroExt.fstHom k k W) T T₀) (s : Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T)
    (hs : (r.comp s).maps = (Hom.id T₀).maps) (hr : (r.comp hu).maps = h₀.maps)
    (r₁ : Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀)
    (s₁ : Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    (hs₁ : (r₁.comp s₁).maps = (Hom.id T₀).maps) :
    ∃ h : Hom ((TrivSqZeroExt.map l).comp ψ) U T₁,
      (TrivSqZeroExt.fstHom k k k).comp ((TrivSqZeroExt.map l).comp ψ) =
        IsScalarTower.toAlgHom k B k ∧ (r₁.comp h).maps = h₀.maps ∧
      ∀ {p : ℕ} (Z : Matrix (Fin p) (Fin p) W) (x : Fin p → T₀.P₀.rows c × T₀.P₁.rows c)
        (y : Fin p → U.P₀.rows c × U.P₁.rows c),
        hu.mapPair ∘ y = T.twistFrame c (oneAddInr k Z).1 (s.mapPair ∘ x) →
        h.mapPair ∘ y = T₁.twistFrame c (oneAddInr k (Z.map l)).1 (s₁.mapPair ∘ x) := by
  obtain ⟨g, hg⟩ := s.exists_factor (χ := TrivSqZeroExt.map l)
    (AlgHom.ext fun x ↦ by simp : TrivSqZeroExt.inlAlgHom k k k =
      (TrivSqZeroExt.map l).comp (TrivSqZeroExt.inlAlgHom k k W)) s₁
  refine ⟨g.comp hu, AlgHom.ext fun x ↦ by simpa using DFunLike.congr_fun hψ x, ?_,
    fun Z x y hy ↦ mapPair_comp_twistFrame hu g hg Z hy⟩
  have hrg : (r₁.comp g).maps = r.maps := s.maps_eq_of_comp (e₁ := r₁.comp g) (e₂ := r)
    (AlgHom.ext fun x ↦ by simp) (by
      rw [hs, ← hs₁]
      exact Hom.maps_comp_congr (h₁ := g.comp s) hg rfl)
  rw [← hr]
  exact Hom.maps_comp_congr (e₁ := r₁.comp g) (h₁ := hu) rfl hrg

variable (T₀) in
omit [Algebra B k] [IsScalarTower k B k] in
/-- The trivial deformation over `k ⊕ W`. -/
theorem exists_trivialDeformation (W : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] :
    ∃ (T : TwoChartTorsor H C (TrivSqZeroExt k W))
      (r : Hom (TrivSqZeroExt.fstHom k k W) T T₀) (s : Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T),
      (r.comp s).maps = (Hom.id T₀).maps := by
  obtain ⟨T, ⟨s⟩⟩ := T₀.exists_hom (TrivSqZeroExt.inlAlgHom k k W)
  obtain ⟨r, hr⟩ := s.exists_factor (χ := TrivSqZeroExt.fstHom k k W)
    (AlgHom.ext fun x ↦ by simp : AlgHom.id k k =
      (TrivSqZeroExt.fstHom k k W).comp (TrivSqZeroExt.inlAlgHom k k W)) (Hom.id T₀)
  exact ⟨T, r, s, hr⟩

/-- A linear map from point derivations to classes, giving the class of every family pulled back
from `U` at first order. -/
theorem exists_classOfDerivation [Algebra.FiniteType k B] {Q : Type u} [AddCommGroup Q] [Module k Q]
    (h₀ : Hom (IsScalarTower.toAlgHom k B k) U T₀)
    (cls : ∀ (W : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W]
      [Module.Finite k W] (T : TwoChartTorsor H C (TrivSqZeroExt k W)),
        Hom (TrivSqZeroExt.fstHom k k W) T T₀ → W ⊗[k] Q)
    (cls_map : ∀ (W W' : Type u) [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
      [IsCentralScalar k W] [Module.Finite k W] [AddCommGroup W'] [Module k W'] [Module kᵐᵒᵖ W']
      [IsCentralScalar k W'] [Module.Finite k W'] (l : W →ₗ[k] W')
      (T : TwoChartTorsor H C (TrivSqZeroExt k W))
      (T' : TwoChartTorsor H C (TrivSqZeroExt k W'))
      (h : Hom (TrivSqZeroExt.fstHom k k W) T T₀) (h' : Hom (TrivSqZeroExt.fstHom k k W') T' T₀)
      (g : Hom (TrivSqZeroExt.map l) T T'), (h'.comp g).maps = h.maps →
        cls W' T' h' = l.rTensor Q (cls W T h)) :
    ∃ cl : Derivation k B k →ₗ[k] Q, ∀ (D : Derivation k B k)
      (ψ : B →ₐ[k] TrivSqZeroExt k k) (T : TwoChartTorsor H C (TrivSqZeroExt k k))
      (h : Hom (TrivSqZeroExt.fstHom k k k) T T₀) (hψ : Hom ψ U T),
      (h.comp hψ).maps = h₀.maps →
      (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k B k →
      (∀ x, (ψ x).snd = D x) → cl D = TensorProduct.lid k Q (cls k T h) := by
  have := Derivation.finite_of_finiteType (k := k) (B := B)
  let ev : B →ₗ[k] Module.Dual k (Derivation k B k) :=
    { toFun := fun x ↦
        { toFun := fun D ↦ D x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_add' := fun x y ↦ LinearMap.ext fun D ↦ D.map_add x y
      map_smul' := fun t x ↦ LinearMap.ext fun D ↦ D.map_smul t x }
  have hev : ∀ x y, ev (x * y) = IsScalarTower.toAlgHom k B k x • ev y +
      IsScalarTower.toAlgHom k B k y • ev x := fun x y ↦ LinearMap.ext fun D ↦ by
    show D (x * y) = _
    rw [D.leibniz, Algebra.smul_def x, Algebra.smul_def y]
    rfl
  let ψe := pointAlgHom (IsScalarTower.toAlgHom k B k) ev hev
  have hψe := pointAlgHom_apply (IsScalarTower.toAlgHom k B k) ev hev
  obtain ⟨Te, ⟨he⟩⟩ := U.exists_hom ψe
  obtain ⟨re, hre⟩ := he.exists_factor
    (χ := TrivSqZeroExt.fstHom k k (Module.Dual k (Derivation k B k)))
    (AlgHom.ext fun x ↦ (hψe x).1.symm) h₀
  refine ⟨
    { toFun := fun D ↦ TensorProduct.lid k Q
        ((Module.Dual.eval k _ D).rTensor Q (cls _ Te re))
      map_add' := fun D D' ↦ by
        rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      map_smul' := fun t D ↦ by
        rw [map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] },
    fun D ψ T h hψ hh hπψ hD ↦ ?_⟩
  have hmap : ψ = (TrivSqZeroExt.map (Module.Dual.eval k _ D)).comp ψe := AlgHom.ext fun x ↦
    TrivSqZeroExt.ext ((DFunLike.congr_fun hπψ x).trans (by simp [ψe, (hψe x).1]))
      ((hD x).trans (by simp [ψe, (hψe x).2]; rfl))
  obtain ⟨g, hg⟩ := he.exists_factor hmap hψ
  have hgh : (h.comp g).maps = re.maps := by
    refine he.maps_eq_of_comp (e₁ := h.comp g) (e₂ := re) (AlgHom.ext fun x ↦ by simp) ?_
    rw [hre, ← hh]
    exact Hom.maps_comp_congr (h₁ := g.comp he) hg rfl
  exact congrArg (TensorProduct.lid k Q) (cls_map _ _ _ Te T re h g hgh).symm

end TwoChartTorsor

namespace UniversalFrames

open TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (F : UniversalFrames C c m a) (i : F.ι)
  [Algebra (F.B i) k] [IsScalarTower k (F.B i) k] {T₀ : TwoChartTorsor H C k}
  {T₁ : TwoChartTorsor H C (TrivSqZeroExt k k)}

/-- The point of a trivialised deformation with a twisted frame. -/
theorem exists_point_twistFrame {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] (hc : FDComod.IsComatrix (k := k) c)
    (h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀)
    {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    (r : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k W) T T₀)
    (s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k W) T₀ T)
    (hs : (r.comp s).maps = (Hom.id T₀).maps) (X : Matrix (Fin a) (Fin a) W) :
    ∃ (ψ : F.B i →ₐ[k] TrivSqZeroExt k W) (h : TwoChartTorsor.Hom ψ (F.U i) T),
      (TrivSqZeroExt.fstHom k k W).comp ψ = IsScalarTower.toAlgHom k (F.B i) k ∧
        (r.comp h).maps = h₀.maps ∧ h.mapPair ∘ F.v i =
          T.twistFrame c (oneAddInr k X).1 (s.mapPair ∘ h₀.mapPair ∘ F.v i) := by
  obtain ⟨ψ, h, hv, hψ, hh⟩ := F.exists_extend i (f := TrivSqZeroExt.fstHom k k W)
    (fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl W x⟩)
    (fun x hx ↦ mem_nilradical.2 ⟨2, by
      have h0 : TrivSqZeroExt.fst x = 0 := hx
      ext <;> simp [pow_two, h0]⟩)
    (s.surjective_cech hc (h₀.surjective_cech hc (F.surjective_cech i)))
    ((s.isFrame hc (h₀.surjective_cech hc (F.surjective_cech_twist i))
      (h₀.isFrame hc (F.surjective_cech_twist i) (F.isFrame i))).changeFrame (oneAddInr k X))
    r h₀ (mapPair_twistFrame_oneAddInr r s hs X _)
  exact ⟨ψ, h, hψ, hh, hv⟩

/-- A linear map from matrices to point derivations, with the pullbacks carrying the frame to the
twists by `1 + X`. -/
theorem exists_derivationOfFrames (hc : FDComod.IsComatrix (k := k) c)
    (h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀)
    (r₁ : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) T₁ T₀)
    (s₁ : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ T₁)
    (hs₁ : (r₁.comp s₁).maps = (Hom.id T₀).maps) :
    ∃ ρ : Matrix (Fin a) (Fin a) k →ₗ[k] Derivation k (F.B i) k,
      ∀ X, ∃ (ψ : F.B i →ₐ[k] TrivSqZeroExt k k) (h : TwoChartTorsor.Hom ψ (F.U i) T₁),
        (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k (F.B i) k ∧
          (∀ x, (ψ x).snd = ρ X x) ∧ (r₁.comp h).maps = h₀.maps ∧ h.mapPair ∘ F.v i =
            T₁.twistFrame c (oneAddInr k X).1 (s₁.mapPair ∘ h₀.mapPair ∘ F.v i) := by
  obtain ⟨Xu, l, hl⟩ := exists_coordinateForm k a
  obtain ⟨T, r, s, hs⟩ := exists_trivialDeformation T₀ (Fin a × Fin a → k)
  obtain ⟨ψ, hu, hψ, hr, hv⟩ := F.exists_point_twistFrame i hc h₀ r s hs Xu
  obtain ⟨ρ, hρ⟩ := exists_derivationFamily hψ l
  refine ⟨ρ, fun X ↦ ?_⟩
  obtain ⟨h, hψ', hh, key⟩ := exists_push_twistFrame (l X) hψ hu r s hs hr r₁ s₁ hs₁
  have hX := key Xu _ _ hv
  simp only [hl] at hX
  exact ⟨_, h, hψ', fun x ↦ by simp [hρ], hh, hX⟩

end UniversalFrames

end ClassicalLanglands.BunG
