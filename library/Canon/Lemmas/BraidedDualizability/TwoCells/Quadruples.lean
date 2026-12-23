/-
Comparisons prescribed on quadruples extend to comparisons on triples.
-/
import Canon.Lemmas.BraidedDualizability.Associator.ComparisonExtension
import Canon.Lemmas.BraidedDualizability.Associator.LeftLinear
import Canon.Lemmas.PrTensor.BalancedFamily

/-!
# Comparisons on quadruples

Let `bMN : M × N → MN`, `bMNP : MN × P → MNP` and `bW : MNP × L → W` be balanced functors, the
first a relative Deligne–Kelly product, and let `H, H' : W ⥤ Z` be cocontinuous functors with
lineators. Isomorphisms `H (((m ⊠ n) ⊠ x) ⊠ l) ≅ H' (((m ⊠ n) ⊠ x) ⊠ l)`, natural and
compatible with the three balancings and the two outer actions, extend to isomorphisms
`H ((z ⊠ x) ⊠ l) ≅ H' ((z ⊠ x) ⊠ l)` with the same properties for triples: for fixed `x` and
`l` they extend in `z`, and each law is an equality of natural transformations in `z`.

* `BraidedDualizability.exists_triples_of_quadruples`.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

variable {k : Type u} [Field k]
variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {MN : Type (u + 1)} [Category.{u} MN] [Preadditive MN] [Linear k MN]

/-- A natural family preceded by the image of a commuting square is natural. -/
theorem natural_precomp {K V : Type*} [Category K] [Category V] {H H' : K ⥤ V} {a₁ a₂ b₁ b₂ : K}
    {a : a₁ ⟶ a₂} {b : b₁ ⟶ b₂} {q : a₁ ⟶ b₁} {q' : a₂ ⟶ b₂} {φ : H.obj b₁ ⟶ H'.obj b₁}
    {φ' : H.obj b₂ ⟶ H'.obj b₂} (hq : a ≫ q' = q ≫ b) (hφ : H.map b ≫ φ' = φ ≫ H'.map b) :
    H.map a ≫ H.map q' ≫ φ' = (H.map q ≫ φ) ≫ H'.map b := by
  rw [← H.map_comp_assoc, hq, H.map_comp_assoc, hφ, Category.assoc]

/-- A natural family followed by the image of a commuting square is natural. -/
theorem natural_postcomp {K V : Type*} [Category K] [Category V] {H H' : K ⥤ V}
    {a₁ a₂ b₁ b₂ : K} {a : a₁ ⟶ a₂} {b : b₁ ⟶ b₂} {q : a₁ ⟶ b₁} {q' : a₂ ⟶ b₂}
    {φ : H.obj a₁ ⟶ H'.obj a₁} {φ' : H.obj a₂ ⟶ H'.obj a₂} (hq : a ≫ q' = q ≫ b)
    (hφ : H.map a ≫ φ' = φ ≫ H'.map a) :
    H.map a ≫ φ' ≫ H'.map q' = (φ ≫ H'.map q) ≫ H'.map b := by
  rw [reassoc_of% hφ, ← H'.map_comp, hq, H'.map_comp, Category.assoc]

/-- A natural family followed through a comparison is natural. -/
theorem natural_precomp₂ {K V : Type*} [Category K] [Category V] {H : K ⥤ V} {a₁ a₂ b₁ b₂ : K}
    {t₁ t₂ u₁ u₂ : V} {a : a₁ ⟶ a₂} {b : b₁ ⟶ b₂} {q : a₁ ⟶ b₁} {q' : a₂ ⟶ b₂}
    {δ : H.obj b₁ ⟶ t₁} {δ' : H.obj b₂ ⟶ t₂} {t : t₁ ⟶ t₂} {w : t₁ ⟶ u₁} {w' : t₂ ⟶ u₂}
    {o : u₁ ⟶ u₂} (hq : a ≫ q' = q ≫ b) (hδ : H.map b ≫ δ' = δ ≫ t) (hw : t ≫ w' = w ≫ o) :
    H.map a ≫ H.map q' ≫ δ' ≫ w' = (H.map q ≫ δ ≫ w) ≫ o := by
  rw [← H.map_comp_assoc, hq, H.map_comp_assoc, reassoc_of% hδ, hw, Category.assoc,
    Category.assoc]

/-- A natural family preceded through a comparison is natural. -/
theorem natural_postcomp₂ {K V : Type*} [Category K] [Category V] {H H' : K ⥤ V}
    {a₁ a₂ b₁ b₂ : K} {u₁ u₂ : V} {a : a₁ ⟶ a₂} {b : b₁ ⟶ b₂} {q : a₁ ⟶ b₁} {q' : a₂ ⟶ b₂}
    {φ : H.obj a₁ ⟶ H'.obj a₁} {φ' : H.obj a₂ ⟶ H'.obj a₂} {δ : H'.obj b₁ ⟶ u₁}
    {δ' : H'.obj b₂ ⟶ u₂} {o : u₁ ⟶ u₂} (hφ : H.map a ≫ φ' = φ ≫ H'.map a)
    (hq : a ≫ q' = q ≫ b) (hδ : H'.map b ≫ δ' = δ ≫ o) :
    H.map a ≫ φ' ≫ H'.map q' ≫ δ' = (φ ≫ H'.map q ≫ δ) ≫ o := by
  rw [reassoc_of% hφ, ← H'.map_comp_assoc, hq, H'.map_comp_assoc, hδ, Category.assoc,
    Category.assoc]

/-- A law at a generating object, read at the source of an invertible morphism. -/
theorem law_at_source {K V : Type*} [Category K] [Category V] {H H' : K ⥤ V} {a b c : K} {t : V}
    {p : a ⟶ b} {r : b ⟶ a} {q : b ⟶ c} {ε : H.obj a ⟶ H'.obj a} {φ : H.obj b ⟶ H'.obj b}
    {X : H.obj c ⟶ t} {Y : H'.obj c ⟶ t} (w : H.map (p ≫ q) ≫ X = ε ≫ H'.map (p ≫ q) ≫ Y)
    (hn : H.map p ≫ φ = ε ≫ H'.map p) (hr : r ≫ p = 𝟙 b) :
    H.map q ≫ X = φ ≫ H'.map q ≫ Y := by
  have e : H.map q = H.map r ≫ H.map (p ≫ q) := by
    rw [← H.map_comp, ← Category.assoc, hr, Category.id_comp]
  rw [e, Category.assoc, w, H'.map_comp, Category.assoc, ← reassoc_of% hn, ← H.map_comp_assoc,
    hr, H.map_id, Category.id_comp]

variable {A C D E : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} C]
  [MonoidalCategory C] [Category.{u} D] [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E]
  [MonoidalLeftAction A M] [MonoidalRightAction C N] [MonoidalLeftAction A MN]
  [MonoidalRightAction C MN]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction D L] [MonoidalRightAction E L]
  {MNP : Type (u + 1)} [Category.{u} MNP] [Preadditive MNP] [Linear k MNP]
  [MonoidalLeftAction A MNP] [MonoidalRightAction D MNP]
  {W : Type (u + 1)} [Category.{u} W] [Preadditive W] [Linear k W]
  [MonoidalLeftAction A W] [MonoidalRightAction E W]
  {Z : Type (u + 1)} [Category.{u} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction A Z] [MonoidalRightAction E Z] [IsLocallyPresentable.{u} Z]
variable (bMN : TensorCat.BalancedFunctor k B M N MN)
  [∀ n : N, Functor.LeftLinear (bMN.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bMN.functor.obj m) C]
  (bMNP : TensorCat.BalancedFunctor k C MN P MNP)
  [∀ x : P, Functor.LeftLinear (bMNP.functor.flip.obj x) A]
  [∀ z : MN, Functor.RightLinear (bMNP.functor.obj z) D]
  (bW : TensorCat.BalancedFunctor k D MNP L W)
  [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
  [∀ y : MNP, Functor.RightLinear (bW.functor.obj y) E]
  (H H' : W ⥤ Z) [H.LeftLinear A] [H.RightLinear E] [H'.LeftLinear A] [H'.RightLinear E]

/-- Isomorphisms prescribed on quadruples, natural and compatible with the balancings and the
outer actions, extend to isomorphisms on triples with the same properties. -/
theorem exists_triples_of_quadruples (hMN : IsRelativeDeligneKellyProduct k bMN)
    (hMNP : IsCocontinuousBilinear k bMNP.functor) (hW : IsCocontinuousBilinear k bW.functor)
    (hH : IsCocontinuousLinear k H) (hH' : IsCocontinuousLinear k H')
    (hMNl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A MN).obj a))
    (hMNr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C MN).obj c))
    (hZl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A Z).obj a))
    (hZr : ∀ d : E, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E Z).obj d))
    (hbMNP : ∀ {z z' : MN} (f : z ⟶ z') (x : P) (d : D),
      (bMNP.functor.map f).app (x ⊙ᵣ d) ≫ δᵣ (bMNP.functor.obj z') x d =
        δᵣ (bMNP.functor.obj z) x d ≫ (bMNP.functor.map f).app x ⊵ᵣ d)
    (hbW : ∀ {y y' : MNP} (f : y ⟶ y') (l : L) (d : E),
      (bW.functor.map f).app (l ⊙ᵣ d) ≫ δᵣ (bW.functor.obj y') l d =
        δᵣ (bW.functor.obj y) l d ≫ (bW.functor.map f).app l ⊵ᵣ d)
    (e : ∀ (m : M) (n : N) (x : P) (l : L),
      H.obj ((bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)).obj l) ≅
        H'.obj ((bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)).obj l))
    (k₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map ((bMN.functor.map f).app n)).app x)).app l) ≫
          (e m' n x l).hom =
        (e m n x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.map ((bMN.functor.map f).app n)).app x)).app l))
    (k₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map ((bMN.functor.obj m).map g)).app x)).app l) ≫
          (e m n' x l).hom =
        (e m n x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.map ((bMN.functor.obj m).map g)).app x)).app l))
    (k₃ : ∀ (m : M) (n : N) {x x' : P} (h : x ⟶ x') (l : L),
      H.map ((bW.functor.map ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).map h)).app l) ≫
          (e m n x' l).hom =
        (e m n x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).map h)).app l))
    (k₄ : ∀ (m : M) (n : N) (x : P) {l l' : L} (s : l ⟶ l'),
      H.map ((bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)).map s) ≫
          (e m n x l').hom =
        (e m n x l).hom ≫
          H'.map ((bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)).map s))
    (k₅ : ∀ (m : M) (β : B) (n : N) (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map (bMN.balancing m β n).hom).app x)).app l) ≫
          (e m (β ⊙ₗ n) x l).hom =
        (e (m ⊙ᵣ β) n x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.map (bMN.balancing m β n).hom).app x)).app l))
    (k₆ : ∀ (m : M) (n : N) (γ : C) (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map (δᵣ (bMN.functor.obj m) n γ)).app x ≫
            (bMNP.balancing ((bMN.functor.obj m).obj n) γ x).hom)).app l) ≫
          (e m n (γ ⊙ₗ x) l).hom =
        (e m (n ⊙ᵣ γ) x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.map (δᵣ (bMN.functor.obj m) n γ)).app x ≫
            (bMNP.balancing ((bMN.functor.obj m).obj n) γ x).hom)).app l))
    (k₇ : ∀ (m : M) (n : N) (x : P) (d : D) (l : L),
      H.map ((bW.functor.map (δᵣ (bMNP.functor.obj ((bMN.functor.obj m).obj n)) x d)).app l ≫
            (bW.balancing ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x) d l).hom) ≫
          (e m n x (d ⊙ₗ l)).hom =
        (e m n (x ⊙ᵣ d) l).hom ≫
          H'.map ((bW.functor.map (δᵣ (bMNP.functor.obj ((bMN.functor.obj m).obj n)) x d)).app l ≫
            (bW.balancing ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x) d l).hom))
    (k₈ : ∀ (α : A) (m : M) (n : N) (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map (δₗ (bMN.functor.flip.obj n) α m)).app x ≫
              δₗ (bMNP.functor.flip.obj x) α ((bMN.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α
              ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)) ≫
          δₗ H α _ ≫ α ⊴ₗ (e m n x l).hom =
        (e (α ⊙ₗ m) n x l).hom ≫
          H'.map ((bW.functor.map ((bMNP.functor.map (δₗ (bMN.functor.flip.obj n) α m)).app x ≫
              δₗ (bMNP.functor.flip.obj x) α ((bMN.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α
              ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)) ≫
          δₗ H' α _)
    (k₉ : ∀ (m : M) (n : N) (x : P) (l : L) (d : E),
      H.map (δᵣ (bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)) l d) ≫
          δᵣ H _ d ≫ (e m n x l).hom ⊵ᵣ d =
        (e m n x (l ⊙ᵣ d)).hom ≫
          H'.map (δᵣ (bW.functor.obj ((bMNP.functor.obj ((bMN.functor.obj m).obj n)).obj x)) l d) ≫
            δᵣ H' _ d) :
    ∃ φ : ∀ (z : MN) (x : P) (l : L),
        H.obj ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l) ≅
          H'.obj ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l),
      (∀ {z z' : MN} (f : z ⟶ z') (x : P) (l : L),
        H.map ((bW.functor.map ((bMNP.functor.map f).app x)).app l) ≫ (φ z' x l).hom =
          (φ z x l).hom ≫ H'.map ((bW.functor.map ((bMNP.functor.map f).app x)).app l)) ∧
      (∀ (z : MN) {x x' : P} (h : x ⟶ x') (l : L),
        H.map ((bW.functor.map ((bMNP.functor.obj z).map h)).app l) ≫ (φ z x' l).hom =
          (φ z x l).hom ≫ H'.map ((bW.functor.map ((bMNP.functor.obj z).map h)).app l)) ∧
      (∀ (z : MN) (x : P) {l l' : L} (s : l ⟶ l'),
        H.map ((bW.functor.obj ((bMNP.functor.obj z).obj x)).map s) ≫ (φ z x l').hom =
          (φ z x l).hom ≫ H'.map ((bW.functor.obj ((bMNP.functor.obj z).obj x)).map s)) ∧
      (∀ (z : MN) (γ : C) (x : P) (l : L),
        H.map ((bW.functor.map (bMNP.balancing z γ x).hom).app l) ≫ (φ z (γ ⊙ₗ x) l).hom =
          (φ (z ⊙ᵣ γ) x l).hom ≫ H'.map ((bW.functor.map (bMNP.balancing z γ x).hom).app l)) ∧
      (∀ (z : MN) (x : P) (d : D) (l : L),
        H.map ((bW.functor.map (δᵣ (bMNP.functor.obj z) x d)).app l ≫
              (bW.balancing ((bMNP.functor.obj z).obj x) d l).hom) ≫ (φ z x (d ⊙ₗ l)).hom =
          (φ z (x ⊙ᵣ d) l).hom ≫ H'.map ((bW.functor.map (δᵣ (bMNP.functor.obj z) x d)).app l ≫
              (bW.balancing ((bMNP.functor.obj z).obj x) d l).hom)) ∧
      (∀ (α : A) (z : MN) (x : P) (l : L),
        H.map ((bW.functor.map (δₗ (bMNP.functor.flip.obj x) α z)).app l ≫
              δₗ (bW.functor.flip.obj l) α ((bMNP.functor.obj z).obj x)) ≫
            δₗ H α ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l) ≫
              α ⊴ₗ (φ z x l).hom =
          (φ (α ⊙ₗ z) x l).hom ≫
            H'.map ((bW.functor.map (δₗ (bMNP.functor.flip.obj x) α z)).app l ≫
              δₗ (bW.functor.flip.obj l) α ((bMNP.functor.obj z).obj x)) ≫
            δₗ H' α ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l)) ∧
      ∀ (z : MN) (x : P) (l : L) (d : E),
        H.map (δᵣ (bW.functor.obj ((bMNP.functor.obj z).obj x)) l d) ≫
            δᵣ H ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l) d ≫ (φ z x l).hom ⊵ᵣ d =
          (φ z x (l ⊙ᵣ d)).hom ≫
            H'.map (δᵣ (bW.functor.obj ((bMNP.functor.obj z).obj x)) l d) ≫
              δᵣ H' ((bW.functor.obj ((bMNP.functor.obj z).obj x)).obj l) d := by
  let G := fun (x : P) (l : L) => bMNP.functor.flip.obj x ⋙ bW.functor.flip.obj l
  have hG : ∀ x l, IsCocontinuousLinear k (G x l) := fun x l => (hMNP.2 x).comp k (hW.2 l)
  have hF : ∀ x l, IsCocontinuousLinear k (G x l ⋙ H) := fun x l => (hG x l).comp k hH
  have hF' : ∀ x l, IsCocontinuousLinear k (G x l ⋙ H') := fun x l => (hG x l).comp k hH'
  choose φ hφ using fun (x : P) (l : L) => PrTensorLemmas.exists_natIso_balanced hMN (hF x l)
    (hF' x l) (fun m n => e m n x l) (fun m _ _ g => k₂ m g x l) (fun f n => k₁ f n x l)
    (fun m β n => k₅ m β n x l)
  have nat : ∀ {z z' : MN} (f : z ⟶ z') (x : P) (l : L),
      H.map ((bW.functor.map ((bMNP.functor.map f).app x)).app l) ≫ (φ x l).hom.app z' =
        (φ x l).hom.app z ≫ H'.map ((bW.functor.map ((bMNP.functor.map f).app x)).app l) :=
    fun f x l => (φ x l).hom.naturality f
  refine ⟨fun z x l => (φ x l).app z, fun f x l => nat f x l, fun z x x' h l => ?_,
    fun z x l l' s => ?_, fun z γ x l => ?_, fun z x d l => ?_, fun α z x l => ?_,
    fun z x l d => ?_⟩
  · have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map f).app x)).app l ≫
            (bW.functor.map ((bMNP.functor.obj z').map h)).app l =
          (bW.functor.map ((bMNP.functor.obj z).map h)).app l ≫
            (bW.functor.map ((bMNP.functor.map f).app x')).app l := by
      intro z z' f
      simp only [← NatTrans.comp_app, ← Functor.map_comp, NatTrans.naturality]
    refine Associator.eq_of_naturality hMN (H := G x l ⋙ H) (H' := G x' l ⋙ H') (hF x l) (hF' x' l)
      (f := fun z => H.map ((bW.functor.map ((bMNP.functor.obj z).map h)).app l) ≫
        (φ x' l).hom.app z)
      (g := fun z => (φ x l).hom.app z ≫
        H'.map ((bW.functor.map ((bMNP.functor.obj z).map h)).app l))
      (fun f => natural_precomp (nq f) (nat f x' l)) (fun f => natural_postcomp (nq f) (nat f x l))
      (fun m n => ?_) z
    rw [hφ, hφ]
    exact k₃ m n h l
  · have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map f).app x)).app l ≫
            (bW.functor.obj ((bMNP.functor.obj z').obj x)).map s =
          (bW.functor.obj ((bMNP.functor.obj z).obj x)).map s ≫
            (bW.functor.map ((bMNP.functor.map f).app x)).app l' :=
      fun f => ((bW.functor.map ((bMNP.functor.map f).app x)).naturality s).symm
    refine Associator.eq_of_naturality hMN (H := G x l ⋙ H) (H' := G x l' ⋙ H') (hF x l) (hF' x l')
      (f := fun z => H.map ((bW.functor.obj ((bMNP.functor.obj z).obj x)).map s) ≫
        (φ x l').hom.app z)
      (g := fun z => (φ x l).hom.app z ≫
        H'.map ((bW.functor.obj ((bMNP.functor.obj z).obj x)).map s))
      (fun f => natural_precomp (nq f) (nat f x l')) (fun f => natural_postcomp (nq f) (nat f x l))
      (fun m n => ?_) z
    rw [hφ, hφ]
    exact k₄ m n x s
  · have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map (f ⊵ᵣ γ)).app x)).app l ≫
            (bW.functor.map (bMNP.balancing z' γ x).hom).app l =
          (bW.functor.map (bMNP.balancing z γ x).hom).app l ≫
            (bW.functor.map ((bMNP.functor.map f).app (γ ⊙ₗ x))).app l := by
      intro z z' f
      simp only [← NatTrans.comp_app, ← Functor.map_comp,
        PrTensorLemmas.balancing_hom_naturality_left]
    refine Associator.eq_of_naturality hMN
      (H := (MonoidalRightAction.curriedAction C MN).obj γ ⋙ G x l ⋙ H)
      (H' := G (γ ⊙ₗ x) l ⋙ H') ((hMNr γ).comp k (hF x l)) (hF' (γ ⊙ₗ x) l)
      (f := fun z => H.map ((bW.functor.map (bMNP.balancing z γ x).hom).app l) ≫
        (φ (γ ⊙ₗ x) l).hom.app z)
      (g := fun z => (φ x l).hom.app (z ⊙ᵣ γ) ≫
        H'.map ((bW.functor.map (bMNP.balancing z γ x).hom).app l))
      (fun f => natural_precomp (nq f) (nat f (γ ⊙ₗ x) l))
      (fun f => natural_postcomp (nq f) (nat (f ⊵ᵣ γ) x l)) (fun m n => ?_) z
    have w := k₆ m n γ x l
    rw [Functor.map_comp, NatTrans.comp_app] at w
    have hn := nat (δᵣ (bMN.functor.obj m) n γ) x l
    rw [hφ] at hn ⊢
    refine (law_at_source (Y := 𝟙 _) (w.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)) hn
      (r := (bW.functor.map ((bMNP.functor.map (μᵣ (bMN.functor.obj m) n γ)).app x)).app l)
      ?_).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
    simp only [← NatTrans.comp_app, ← Functor.map_comp, Functor.RightLinear.μᵣ_comp_δᵣ]
    simp
  · have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map f).app (x ⊙ᵣ d))).app l ≫
            ((bW.functor.map (δᵣ (bMNP.functor.obj z') x d)).app l ≫
              (bW.balancing ((bMNP.functor.obj z').obj x) d l).hom) =
          ((bW.functor.map (δᵣ (bMNP.functor.obj z) x d)).app l ≫
              (bW.balancing ((bMNP.functor.obj z).obj x) d l).hom) ≫
            (bW.functor.map ((bMNP.functor.map f).app x)).app (d ⊙ₗ l) := by
      intro z z' f
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hbMNP, Functor.map_comp,
        NatTrans.comp_app_assoc, PrTensorLemmas.balancing_hom_naturality_left, Category.assoc]
    refine Associator.eq_of_naturality hMN
      (H := G (x ⊙ᵣ d) l ⋙ H) (H' := G x (d ⊙ₗ l) ⋙ H') (hF _ l) (hF' x _)
      (f := fun z => H.map ((bW.functor.map (δᵣ (bMNP.functor.obj z) x d)).app l ≫
          (bW.balancing ((bMNP.functor.obj z).obj x) d l).hom) ≫ (φ x (d ⊙ₗ l)).hom.app z)
      (g := fun z => (φ (x ⊙ᵣ d) l).hom.app z ≫
        H'.map ((bW.functor.map (δᵣ (bMNP.functor.obj z) x d)).app l ≫
          (bW.balancing ((bMNP.functor.obj z).obj x) d l).hom))
      (fun f => natural_precomp (nq f) (nat f x _)) (fun f => natural_postcomp (nq f) (nat f _ l))
      (fun m n => ?_) z
    rw [hφ, hφ]
    exact k₇ m n x d l
  · let S := fun z => (bW.functor.map (δₗ (bMNP.functor.flip.obj x) α z)).app l ≫
      δₗ (bW.functor.flip.obj l) α ((bMNP.functor.obj z).obj x)
    have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map (α ⊴ₗ f)).app x)).app l ≫ S z' =
          S z ≫ α ⊴ₗ ((bW.functor.map ((bMNP.functor.map f).app x)).app l) := by
      intro z z' f
      have e₁ : (bMNP.functor.map (α ⊴ₗ f)).app x ≫ δₗ (bMNP.functor.flip.obj x) α z' =
          δₗ (bMNP.functor.flip.obj x) α z ≫ α ⊴ₗ (bMNP.functor.map f).app x :=
        δₗ_naturality_right (bMNP.functor.flip.obj x) α f
      have e₂ : (bW.functor.map (α ⊴ₗ (bMNP.functor.map f).app x)).app l ≫
            δₗ (bW.functor.flip.obj l) α ((bMNP.functor.obj z').obj x) =
          δₗ (bW.functor.flip.obj l) α ((bMNP.functor.obj z).obj x) ≫
            α ⊴ₗ ((bW.functor.map ((bMNP.functor.map f).app x)).app l) :=
        δₗ_naturality_right (bW.functor.flip.obj l) α ((bMNP.functor.map f).app x)
      simp only [S, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, e₁]
      rw [Functor.map_comp, NatTrans.comp_app_assoc, e₂]
    refine Associator.eq_of_naturality hMN
      (H := (MonoidalLeftAction.curriedAction A MN).obj α ⋙ G x l ⋙ H)
      (H' := G x l ⋙ H' ⋙ (MonoidalLeftAction.curriedAction A Z).obj α)
      ((hMNl α).comp k (hF x l)) ((hG x l).comp k (hH'.comp k (hZl α)))
      (f := fun z => H.map (S z) ≫ δₗ H α _ ≫ α ⊴ₗ (φ x l).hom.app z)
      (g := fun z => (φ x l).hom.app (α ⊙ₗ z) ≫ H'.map (S z) ≫ δₗ H' α _)
      (fun {z z'} f => ?_) (fun {z z'} f => ?_) (fun m n => ?_) z
    · exact natural_precomp₂ (nq f) (δₗ_naturality_right H α _)
        ((MonoidalLeftAction.actionHomRight_comp _ _ _).symm.trans ((congrArg _ (nat f x l)).trans
          (MonoidalLeftAction.actionHomRight_comp _ _ _)))
    · exact natural_postcomp₂ (nat (α ⊴ₗ f) x l) (nq f) (δₗ_naturality_right H' α _)
    · have w := k₈ α m n x l
      rw [bW.functor.map_comp, NatTrans.comp_app, Category.assoc] at w
      have hn := nat (δₗ (bMN.functor.flip.obj n) α m) x l
      dsimp only [Functor.flip_obj_obj] at hn w ⊢
      rw [hφ] at hn ⊢
      refine law_at_source w hn
        (r := (bW.functor.map ((bMNP.functor.map (μₗ (bMN.functor.flip.obj n) α m)).app x)).app l)
        ?_
      rw [← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
        Functor.LeftLinear.μₗ_comp_δₗ]
      simp
  · let S := fun z => δᵣ (bW.functor.obj ((bMNP.functor.obj z).obj x)) l d
    have nq : ∀ {z z' : MN} (f : z ⟶ z'),
        (bW.functor.map ((bMNP.functor.map f).app x)).app (l ⊙ᵣ d) ≫ S z' =
          S z ≫ ((bW.functor.map ((bMNP.functor.map f).app x)).app l) ⊵ᵣ d :=
      fun f => hbW _ l d
    refine Associator.eq_of_naturality hMN (H := G x (l ⊙ᵣ d) ⋙ H)
      (H' := G x l ⋙ H' ⋙ (MonoidalRightAction.curriedAction E Z).obj d)
      (hF x _) ((hG x l).comp k (hH'.comp k (hZr d)))
      (f := fun z => H.map (S z) ≫ δᵣ H _ d ≫ (φ x l).hom.app z ⊵ᵣ d)
      (g := fun z => (φ x (l ⊙ᵣ d)).hom.app z ≫ H'.map (S z) ≫ δᵣ H' _ d)
      (fun {z z'} f => ?_) (fun {z z'} f => ?_) (fun m n => ?_) z
    · exact natural_precomp₂ (nq f) (δᵣ_naturality_left H _ d)
        ((MonoidalRightAction.comp_actionHomLeft _ _ _).symm.trans
          ((congrArg (· ⊵ᵣ d) (nat f x l)).trans (MonoidalRightAction.comp_actionHomLeft _ _ _)))
    · exact natural_postcomp₂ (nat f x (l ⊙ᵣ d)) (nq f) (δᵣ_naturality_left H' _ d)
    · rw [hφ, hφ]
      exact k₉ m n x l d

end BraidedDualizability
