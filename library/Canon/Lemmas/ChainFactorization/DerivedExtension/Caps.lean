/-
Morphisms into an object as chains in a summand of the morphisms into another.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Summand
import Canon.Lemmas.ChainFactorization.DerivedExtension.TorHomology

/-!
# Caps

Let `f : A ⟶ B` be fully faithful and let `g : A ⟶ C` be a quasi-isomorphism of dg symmetric
monoidal categories.  A closed morphism `α : b ⟶ f c` is a cap of `b` if composition with it is a
quasi-isomorphism from the morphisms `f a ⟶ b` onto a summand of the morphisms `g a ⟶ g c`, up to a
shift.  Then derived tensor products with the functor `a ↦ B(f a, b)`, and their products, are those
with the summand.

## Main definitions

* `ChainFactorization.DerivedExtension.IsCap`

## Main results

* `ChainFactorization.DerivedExtension.IsCap.hasTor_iff`
* `ChainFactorization.DerivedExtension.IsCap.isHSplit_iff`
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open StatementNotions.OpenModuli (IsQuasiFullyFaithful)

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
  [DGSymmetricMonoidalCategory R C] {f : DGSymmetricMonoidalFunctor R A B}
  {g : DGSymmetricMonoidalFunctor R A C} {b b' : B} {c c' : A} {t t' : C} {k k' : ℤ}

/-- A faithful functor reflects degrees. -/
theorem mem_of_map_mem {a a' : A} (hf : Function.Injective (f.map : (a ⟶ a') → _)) {n : ℤ}
    {y : a ⟶ a'} (hy : f.map y ∈ homDeg (f.obj a) (f.obj a') n) : y ∈ homDeg a a' n := by
  have e : mapLinear f a a' ∘ₗ part (GComplex.hom a a') n =
      part (GComplex.hom (f.obj a) (f.obj a')) n ∘ₗ mapLinear f a a' :=
    (GComplex.hom a a').hom_ext fun m x hx => by
      rw [LinearMap.comp_apply, part_of_mem _ hx, apply_ite (mapLinear f a a'), map_zero]
      exact (part_of_mem (GComplex.hom (f.obj a) (f.obj a')) (f.map_mem hx)).symm
  have h : f.map (part (GComplex.hom a a') n y) = f.map y :=
    (LinearMap.congr_fun e y).trans
      ((part_of_mem (GComplex.hom (f.obj a) (f.obj a')) hy).trans (if_pos rfl))
  exact hf h ▸ part_mem (GComplex.hom a a') n y

variable (f g) in
/-- A closed morphism `α : b ⟶ f c` of degree `-k` is a *cap* of `b` if composition with it and then
with `θ : g c ⟶ t` is a quasi-isomorphism from the morphisms `f a ⟶ b` onto the summand `S` of the
morphisms `g a ⟶ t`. -/
structure IsCap (S : Summand (homFunctor (.id R C) t)) (k : ℤ) (α : b ⟶ f.obj c)
    (θ : g.obj c ⟶ t) : Prop where
  mem : α ∈ homDeg b (f.obj c) (-k)
  d_eq_zero : d b (f.obj c) α = 0
  exists_isHomologyIso : ∀ a : A, ∃ r : (f.obj a ⟶ b) →ₗ[R] S.functor.obj (g.obj a),
    (∀ (x : f.obj a ⟶ b) (y : a ⟶ c), f.map y = x ≫ α → (r x).1 = g.map y ≫ θ) ∧
      IsHomologyIso (d (f.obj a) b) ((shiftFunctor S.functor k).d (g.obj a)) r

namespace IsCap

variable {S : Summand (homFunctor (.id R C) t)} {S' : Summand (homFunctor (.id R C) t')}
  {S'' : Summand (homFunctor (.id R C) (tensorObj t t'))} {α : b ⟶ f.obj c} {α' : b' ⟶ f.obj c'}
  {θ : g.obj c ⟶ t} {θ' : g.obj c' ⟶ t'}

/-- Composition with a cap is a map of contravariant functors. -/
theorem exists_hom (h : IsCap f g S k α θ) (hf : ∀ a a' : A, Function.Bijective
      (f.map : (a ⟶ a') → _)) (hθ : θ ∈ homDeg (g.obj c) t 0) :
    ∃ r : ContravariantFunctor.Hom (homFunctor f b) (precomp g (shiftFunctor S.functor k)),
      (∀ (a : A) (x : f.obj a ⟶ b) (y : a ⟶ c), f.map y = x ≫ α →
        (r.app a x).1 = g.map y ≫ θ) ∧
      ∀ a, IsHomologyIso ((homFunctor f b).d a) ((shiftFunctor S.functor k).d (g.obj a))
        (r.app a) := by
  choose r hr hq using h.exists_isHomologyIso
  refine ⟨⟨r, fun {a n x} hx => ?_, fun {a} x => LinearMap.congr_fun (hq a).1 x,
    fun {a a'} φ x => Subtype.ext ?_⟩, hr, hq⟩
  · obtain ⟨y, hy⟩ := (hf a c).2 (x ≫ α)
    show (r a x).1 ∈ homDeg (g.obj a) t (n - k)
    rw [hr a x y hy, ← add_zero (n - k)]
    exact comp_mem (g.map_mem (mem_of_map_mem (hf a c).1 (hy ▸ comp_mem hx h.mem))) hθ
  · obtain ⟨y, hy⟩ := (hf a' c).2 (x ≫ α)
    refine (hr a (f.map φ ≫ x) (φ ≫ y) (by rw [f.map_comp, hy, Category.assoc])).trans ?_
    rw [g.map_comp, Category.assoc, ← hr a' x y hy]
    rfl

/-- Derived tensor products with the functor `a ↦ B(f a, b)` are those with the summand. -/
theorem hasTor_iff (q : Splitting g) (h : IsCap f g S k α θ) (hf : ∀ a a' : A, Function.Bijective
      (f.map : (a ⟶ a') → _)) (hθ : θ ∈ homDeg (g.obj c) t 0) (Q : FlatResolution R A)
    (Q' : FlatResolution R C) (hobj : Function.Surjective g.obj) (hg : IsQuasiFullyFaithful g)
    {Φ : LeftModule.{u, u, u, u} R A} {Ψ : LeftModule.{u, u, u, u} R C}
    {φ : Φ ⟶ (restrict g).obj Ψ} (hφ : quasiIso φ) {H : ℤ → ModuleCat.{u} R} :
    HasTor (homFunctor f b) Φ H ↔ HasTor (shiftFunctor S.functor k) Ψ H := by
  obtain ⟨r, -, hr⟩ := h.exists_hom hf hθ
  exact hasTor_iff_of_functor q Q Q' hobj hg hr hφ

/-- Products with the functors `a ↦ B(f a, b)` are those with the summands, if tensor products of
caps are caps. -/
theorem isHSplit_iff (s : Splitting f) (q : Splitting g)
    {θ'' : g.obj (tensorObj c c') ⟶ tensorObj t t'} (h : IsCap f g S k α θ)
    (h' : IsCap f g S' k' α' θ') (h'' : IsCap f g S'' (k + k') (tensorHom α α' ≫ f.μ c c') θ'')
    (hθ' : θ'' = q.ν c c' ≫ tensorHom θ θ')
    (hf : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _))
    (h₀ : θ ∈ homDeg (g.obj c) t 0) (h₀' : θ' ∈ homDeg (g.obj c') t' 0) (Q : FlatResolution R A)
    (hobj : Function.Surjective g.obj) (hg : IsQuasiFullyFaithful g)
    (hS : ∀ a a' x x', S''.proj _ ((homPairing (idSplitting R C) t t').mul a a' (S.proj a x)
        (S'.proj a' x')) =
      (homPairing (idSplitting R C) t t').mul a a' (S.proj a x) (S'.proj a' x')) :
    (homPairing s b b').IsHSplit ↔
      ((Summand.pairing S S' S'' (homPairing (idSplitting R C) t t') hS).shift k k').IsHSplit := by
  obtain ⟨r, hr, hq⟩ := h.exists_hom hf h₀
  obtain ⟨r', hr', hq'⟩ := h'.exists_hom hf h₀'
  obtain ⟨r'', hr'', hq''⟩ := h''.exists_hom hf (by
    rw [hθ', ← add_zero (0 : ℤ)]
    exact comp_mem (q.ν_mem c c').1 (tensorHom_mem h₀ h₀'))
  refine Pairing.isHSplit_iff_of_functor q Q hobj hg hq hq' hq'' fun a a' x x' => Subtype.ext ?_
  obtain ⟨y', hy'⟩ := (hf a' c').2 (x' ≫ α')
  refine (GComplex.hom (f.obj a) b).induction (P := fun x =>
    (r''.app (tensorObj a a') ((homPairing s b b').mul a a' x x')).1 =
      ((shiftFunctor S''.functor (k + k')).act (q.ν a a') (((Summand.pairing S S' S''
        (homPairing (idSplitting R C) t t') hS).shift k k').mul (g.obj a) (g.obj a')
          (r.app a x) (r'.app a' x'))).1) (by simp) (fun {n x} hx => ?_) (fun x y hx hy => by
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hx, hy]) x
  obtain ⟨y, hy⟩ := (hf a c).2 (x ≫ α)
  have e : f.map (koszul R (n * -k') • tensorHom y y') =
      (s.ν a a' ≫ tensorHom x x') ≫ tensorHom α α' ≫ f.μ c c' := by
    rw [f.map_smul, Category.assoc, ← Category.assoc (tensorHom x x'),
      tensorHom_comp α x' hx h'.mem, negOnePow_smul (R := R), Linear.smul_comp, Linear.comp_smul,
      ← hy, ← hy', f.μ_natural, ← Category.assoc, s.ν_μ, Category.id_comp]
  have e' : ((Summand.pairing S S' S'' (homPairing (idSplitting R C) t t') hS).shift k k').mul
      (g.obj a) (g.obj a') (r.app a x) (r'.app a' x') = koszul R (k' * n) •
        (Summand.pairing S S' S'' (homPairing (idSplitting R C) t t') hS).mul (g.obj a) (g.obj a')
          (r.app a x) (r'.app a' x') :=
    (congrArg (fun z => (Summand.pairing S S' S'' (homPairing (idSplitting R C) t t') hS).mul _ _ z
      (r'.app a' x')) (scale_apply (GComplex.shift (ofFamily S.functor.toComplexFamily (g.obj a)) k)
        _ (r.app_mem hx))).trans (LinearMap.congr_fun (map_smul _ _ _) _)
  refine (hr'' _ _ _ e).trans (Eq.trans ?_ (congrArg (fun z =>
    ((shiftFunctor S''.functor (k + k')).act (q.ν a a') z).1) e').symm)
  have e₁ : (r.app a x).1 = g.map y ≫ θ := hr a x y hy
  have e₂ : (r'.app a' x').1 = g.map y' ≫ θ' := hr' a' x' y' hy'
  have hy₀ := mem_of_map_mem (hf a c).1 (hy ▸ comp_mem hx h.mem)
  refine Eq.trans ?_ (congrArg₂ (fun (u : g.obj a ⟶ t) (v : g.obj a' ⟶ t') => q.ν a a' ≫
    (koszul R (k' * n) • (𝟙 (tensorObj (g.obj a) (g.obj a')) ≫ tensorHom u v))) e₁ e₂).symm
  rw [hθ', g.map_smul, Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← Category.assoc,
    ← q.natural, Category.assoc, tensorHom_comp θ _ (g.map_mem hy₀) h₀', mul_zero,
    Int.negOnePow_zero, one_smul,
    koszul_congr (m := n * -k') (n := k' * n) ⟨-(n * k'), by ring⟩]

end IsCap

end ChainFactorization.DerivedExtension
