/-
The triangle of the associativity equivalence and the unit constraints.
-/
import Canon.Lemmas.BraidedDualizability.TwoCells.Triples
import Canon.BraidedDualizability.BimoduleAdjunction

/-!
# The triangle of relative products

For bimodule categories `M` and `N` composable along `D`, the associativity equivalence
`(M ⊠ D) ⊠ N → M ⊠ (D ⊠ N)` followed by the left unit constraint on the second factor is the
right unit constraint on the first factor. Both are read on triples `(m, d, n)` as functors to
the objects `(m ⊙ d) ⊠ n`, compatibly with all the structure.

* `BraidedDualizability.TwoCells.exists_iso_of_isLeftUnit`, `exists_iso_of_isRightUnit`: unit
  constraints on pure tensors.
* `BraidedDualizability.TwoCells.nonempty_iso_bimodAssociator_triangle`: the triangle.
* `BraidedDualizability.TwoCells.nonempty_iso_associator_triangle`: the triangle for centered
  bimodule categories.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.BimoduleCategory (middleAssocIso)

variable {k : Type u} [Field k]

section units

variable {A B : TensCat k} {M M' : BimodCatB A B}

/-- A functor induced from a composite with the regular bimodule category to the left unit
constraint is, on pure tensors, the left action. -/
theorem exists_iso_of_isLeftUnit {c : BimodCatB.Composite (BimodCatB.regular A) M M'}
    {l : BimodCatB.Composite (BimodCatB.regular A) M M} {lam : M' ⟶ M}
    (hl : IsLeftUnitBimodComposite l)
    (h : BimodCatB.IsInducedFunctor c l (𝟙 (BimodCatB.regular A)) (𝟙 M) lam) :
    ∃ ℓ : ∀ (a : A.carrier) (m : M.carrier),
        lam.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj a).obj m) ≅ a ⊙ₗ m,
      (∀ {a a' : A.carrier} (f : a ⟶ a') (m : M.carrier),
        lam.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map f).app m) ≫ (ℓ a' m).hom =
          (ℓ a m).hom ≫ f ⊵ₗ m) ∧
      (∀ (a : A.carrier) {m m' : M.carrier} (g : m ⟶ m'),
        lam.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj a).map g) ≫ (ℓ a m').hom =
          (ℓ a m).hom ≫ a ⊴ₗ g) ∧
      (∀ (a a' : A.carrier) (m : M.carrier),
        lam.toBimoduleFunctor.toFunctor.map (c.functor.balancing a a' m).hom ≫
            (ℓ a (a' ⊙ₗ m)).hom =
          (ℓ (a ⊗ a') m).hom ≫ (αₗ a a' m).hom) ∧
      (∀ (a' a : A.carrier) (m : M.carrier),
        lam.toBimoduleFunctor.toFunctor.map ((c.leftLinear m).δₗ a' a) ≫
            δₗ lam.toBimoduleFunctor.toFunctor a' ((c.functor.functor.obj a).obj m) ≫
              a' ⊴ₗ (ℓ a m).hom =
          (ℓ (a' ⊗ a) m).hom ≫ (αₗ a' a m).hom) ∧
      ∀ (a : A.carrier) (m : M.carrier) (b : B.carrier),
        lam.toBimoduleFunctor.toFunctor.map (δᵣ (c.functor.functor.obj a) m b) ≫
            δᵣ lam.toBimoduleFunctor.toFunctor ((c.functor.functor.obj a).obj m) b ≫
              (ℓ a m).hom ⊵ᵣ b =
          (ℓ a (m ⊙ᵣ b)).hom ≫ (middleAssocIso a m b).inv := by
  obtain ⟨e, en, eb, el, er⟩ := hl
  obtain ⟨i', i₀, ib, il, ir⟩ := h
  let L := lam.toBimoduleFunctor.toFunctor
  let l₂ := l.functor.functor
  let i : ∀ (a : A.carrier) (m : M.carrier),
      L.obj ((c.functor.functor.obj a).obj m) ≅ (l₂.obj a).obj m := i'
  refine ⟨fun a m => i a m ≪≫ e a m, fun {a a'} f m => ?_, fun a {m m'} g => ?_,
    fun a a' m => ?_, fun a' a m => ?_, fun a m b => ?_⟩
  · have h₁ : L.map ((c.functor.functor.map f).app m ≫ (c.functor.functor.obj a').map (𝟙 m)) ≫
        (i a' m).hom = (i a m).hom ≫ (l₂.map f).app m ≫ (l₂.obj a').map (𝟙 m) := i₀ f (𝟙 m)
    have h₂ := en f (𝟙 m)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      MonoidalLeftAction.actionHom_id] at h₁ h₂
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  · have h₁ : L.map ((c.functor.functor.map (𝟙 a)).app m ≫ (c.functor.functor.obj a).map g) ≫
        (i a m').hom = (i a m).hom ≫ (l₂.map (𝟙 a)).app m ≫ (l₂.obj a).map g := i₀ (𝟙 a) g
    have h₂ := en (𝟙 a) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalLeftAction.id_actionHom] at h₁ h₂
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  · have h₁ : L.map (c.functor.balancing a a' m).hom ≫ (i a (a' ⊙ₗ m)).hom ≫
        (l₂.obj a).map (𝟙 (a' ⊙ₗ m)) =
      (i (a ⊗ a') m).hom ≫ (l₂.map (𝟙 (a ⊗ a'))).app m ≫
        (l.functor.balancing a a' m).hom := ib a a' m
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp] at h₁
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, eb]
  · have h₁ : L.map ((c.leftLinear m).δₗ a' a) ≫
        δₗ L a' ((c.functor.functor.obj a).obj m) ≫ a' ⊴ₗ (i a m).hom =
      (i (a' ⊗ a) m).hom ≫ (l₂.map (𝟙 (a' ⊗ a))).app m ≫ (l.leftLinear m).δₗ a' a := il a' a m
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h₁
    simp only [Iso.trans_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h₁, el]
  · have h₁ : L.map (δᵣ (c.functor.functor.obj a) m b) ≫
        δᵣ L ((c.functor.functor.obj a).obj m) b ≫ (i a m).hom ⊵ᵣ b =
      (i a (m ⊙ᵣ b)).hom ≫ (l₂.obj a).map (𝟙 (m ⊙ᵣ b)) ≫
        δᵣ (l₂.obj a) m b := ir a m b
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h₁
    simp only [Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h₁, er]

/-- A functor induced from a composite with the regular bimodule category to the right unit
constraint is, on pure tensors, the right action. -/
theorem exists_iso_of_isRightUnit {c : BimodCatB.Composite M (BimodCatB.regular B) M'}
    {r : BimodCatB.Composite M (BimodCatB.regular B) M} {rho : M' ⟶ M}
    (hr : IsRightUnitBimodComposite r)
    (h : BimodCatB.IsInducedFunctor c r (𝟙 M) (𝟙 (BimodCatB.regular B)) rho) :
    ∃ ν : ∀ (m : M.carrier) (b : B.carrier),
        rho.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj b) ≅ m ⊙ᵣ b,
      (∀ {m m' : M.carrier} (f : m ⟶ m') (b : B.carrier),
        rho.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map f).app b) ≫ (ν m' b).hom =
          (ν m b).hom ≫ f ⊵ᵣ b) ∧
      (∀ (m : M.carrier) {b b' : B.carrier} (g : b ⟶ b'),
        rho.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj m).map g) ≫ (ν m b').hom =
          (ν m b).hom ≫ m ⊴ᵣ g) ∧
      (∀ (m : M.carrier) (b b' : B.carrier),
        rho.toBimoduleFunctor.toFunctor.map (c.functor.balancing m b b').hom ≫
            (ν m (b ⊗ b')).hom =
          (ν (m ⊙ᵣ b) b').hom ≫ (αᵣ m b b').inv) ∧
      (∀ (a : A.carrier) (m : M.carrier) (b : B.carrier),
        rho.toBimoduleFunctor.toFunctor.map (δₗ (c.functor.functor.flip.obj b) a m) ≫
            δₗ rho.toBimoduleFunctor.toFunctor a ((c.functor.functor.obj m).obj b) ≫
              a ⊴ₗ (ν m b).hom =
          (ν (a ⊙ₗ m) b).hom ≫ (middleAssocIso a m b).hom) ∧
      ∀ (m : M.carrier) (b b' : B.carrier),
        rho.toBimoduleFunctor.toFunctor.map ((c.rightLinear m).δᵣ b b') ≫
            δᵣ rho.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj b) b' ≫
              (ν m b).hom ⊵ᵣ b' =
          (ν m (b ⊗ b')).hom ≫ (αᵣ m b b').hom := by
  obtain ⟨e, en, eb, el, er⟩ := hr
  obtain ⟨i', i₀, ib, il, ir⟩ := h
  let L := rho.toBimoduleFunctor.toFunctor
  let r₂ := r.functor.functor
  let i : ∀ (m : M.carrier) (b : B.carrier),
      L.obj ((c.functor.functor.obj m).obj b) ≅ (r₂.obj m).obj b := i'
  refine ⟨fun m b => i m b ≪≫ e m b, fun {m m'} f b => ?_, fun m {b b'} g => ?_,
    fun m b b' => ?_, fun a m b => ?_, fun m b b' => ?_⟩
  · have h₁ : L.map ((c.functor.functor.map f).app b ≫ (c.functor.functor.obj m').map (𝟙 b)) ≫
        (i m' b).hom = (i m b).hom ≫ (r₂.map f).app b ≫ (r₂.obj m').map (𝟙 b) := i₀ f (𝟙 b)
    have h₂ := en f (𝟙 b)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
      MonoidalRightAction.actionHom_id] at h₁ h₂
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  · have h₁ : L.map ((c.functor.functor.map (𝟙 m)).app b ≫ (c.functor.functor.obj m).map g) ≫
        (i m b').hom = (i m b).hom ≫ (r₂.map (𝟙 m)).app b ≫ (r₂.obj m).map g := i₀ (𝟙 m) g
    have h₂ := en (𝟙 m) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalRightAction.id_actionHom] at h₁ h₂
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  · have h₁ : L.map (c.functor.balancing m b b').hom ≫ (i m (b ⊗ b')).hom ≫
        (r₂.obj m).map (𝟙 (b ⊗ b')) =
      (i (m ⊙ᵣ b) b').hom ≫ (r₂.map (𝟙 (m ⊙ᵣ b))).app b' ≫
        (r.functor.balancing m b b').hom := ib m b b'
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp] at h₁
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% h₁, eb]
  · have h₁ : L.map (δₗ (c.functor.functor.flip.obj b) a m) ≫
        δₗ L a ((c.functor.functor.obj m).obj b) ≫ a ⊴ₗ (i m b).hom =
      (i (a ⊙ₗ m) b).hom ≫ (r₂.map (𝟙 (a ⊙ₗ m))).app b ≫
        δₗ (r₂.flip.obj b) a m := il a m b
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h₁
    simp only [Iso.trans_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h₁, el]
  · have h₁ : L.map ((c.rightLinear m).δᵣ b b') ≫
        δᵣ L ((c.functor.functor.obj m).obj b) b' ≫ (i m b).hom ⊵ᵣ b' =
      (i m (b ⊗ b')).hom ≫ (r₂.obj m).map (𝟙 (b ⊗ b')) ≫ (r.rightLinear m).δᵣ b b' := ir m b b'
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h₁
    simp only [Iso.trans_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h₁, er]

end units

section readings

variable {A B C : TensCat k} {M MR : BimodCatB A B} {N RN : BimodCatB B C}
  {X Y Z : BimodCatB A C}

/-- `T` reads the functor `H` on the triples `(m ⊠ b) ⊠ n` as `(m, b, n) ↦ (m ⊙ b) ⊠ n`,
naturally and compatibly with the balancings and the outer actions. -/
structure IsTriangleReading (cP : BimodCatB.Composite M (BimodCatB.regular B) MR)
    (cX : BimodCatB.Composite MR N X) (cZ : BimodCatB.Composite M N Z) (H : X ⟶ Z)
    (T : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n) ≅
        (cZ.functor.functor.obj (m ⊙ᵣ b)).obj n) : Prop where
  natural_fst : ∀ {m m' : M.carrier} (f : m ⟶ m') (b : B.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.map ((cP.functor.functor.map f).app b)).app n) ≫ (T m' b n).hom =
      (T m b n).hom ≫ (cZ.functor.functor.map (f ⊵ᵣ b)).app n
  natural_snd : ∀ (m : M.carrier) {b b' : B.carrier} (g : b ⟶ b') (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app n) ≫ (T m b' n).hom =
      (T m b n).hom ≫ (cZ.functor.functor.map (m ⊴ᵣ g)).app n
  natural_thd : ∀ (m : M.carrier) (b : B.carrier) {n n' : N.carrier} (h : n ⟶ n'),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).map h) ≫ (T m b n').hom =
      (T m b n).hom ≫ (cZ.functor.functor.obj (m ⊙ᵣ b)).map h
  balancing_fst : ∀ (m : M.carrier) (β b : B.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.map (cP.functor.balancing m β b).hom).app n) ≫
          (T m (β ⊗ b) n).hom =
      (T (m ⊙ᵣ β) b n).hom ≫ (cZ.functor.functor.map (αᵣ m β b).inv).app n
  balancing_snd : ∀ (m : M.carrier) (b γ : B.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.map ((cP.rightLinear m).δᵣ b γ)).app n ≫
          (cX.functor.balancing ((cP.functor.functor.obj m).obj b) γ n).hom) ≫
          (T m b (γ ⊙ₗ n)).hom =
      (T m (b ⊗ γ) n).hom ≫ (cZ.functor.functor.map (αᵣ m b γ).hom).app n ≫
        (cZ.functor.balancing (m ⊙ᵣ b) γ n).hom
  left : ∀ (a : A.carrier) (m : M.carrier) (b : B.carrier) (n : N.carrier),
    H.toBimoduleFunctor.toFunctor.map
        ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj b) a m)).app n ≫
          δₗ (cX.functor.functor.flip.obj n) a ((cP.functor.functor.obj m).obj b)) ≫
        δₗ H.toBimoduleFunctor.toFunctor a
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n) ≫
          a ⊴ₗ (T m b n).hom =
      (T (a ⊙ₗ m) b n).hom ≫ (cZ.functor.functor.map (middleAssocIso a m b).hom).app n ≫
        δₗ (cZ.functor.functor.flip.obj n) a (m ⊙ᵣ b)
  right : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier) (x : C.carrier),
    H.toBimoduleFunctor.toFunctor.map
        (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)) n x) ≫
        δᵣ H.toBimoduleFunctor.toFunctor
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n) x ≫
          (T m b n).hom ⊵ᵣ x =
      (T m b (n ⊙ᵣ x)).hom ≫ δᵣ (cZ.functor.functor.obj (m ⊙ᵣ b)) n x

variable {cP : BimodCatB.Composite M (BimodCatB.regular B) MR}
  {cX : BimodCatB.Composite MR N X} {cQ : BimodCatB.Composite (BimodCatB.regular B) N RN}
  {cY : BimodCatB.Composite M RN Y} {cZ : BimodCatB.Composite M N Z}

/-- The right unit constraint on the first factor reads triples as `(m ⊙ b) ⊠ n`. -/
theorem exists_reading_of_isRightUnit
    {r : BimodCatB.Composite M (BimodCatB.regular B) M} (hr : IsRightUnitBimodComposite r)
    {rho : MR ⟶ M} (hrho : BimodCatB.IsInducedFunctor cP r (𝟙 M) (𝟙 (BimodCatB.regular B)) rho)
    {rhoN : X ⟶ Z} (h : BimodCatB.IsInducedFunctor cX cZ rho (𝟙 N) rhoN) :
    ∃ T, IsTriangleReading cP cX cZ rhoN T := by
  obtain ⟨ν, ν₁, ν₂, νb, νl, νr⟩ := exists_iso_of_isRightUnit hr hrho
  obtain ⟨i', i₀, ib, il, ir⟩ := h
  let L := rhoN.toBimoduleFunctor.toFunctor
  let R := rho.toBimoduleFunctor.toFunctor
  let z := cZ.functor.functor
  let i : ∀ (p : MR.carrier) (n : N.carrier),
      L.obj ((cX.functor.functor.obj p).obj n) ≅ (z.obj (R.obj p)).obj n := i'
  have i₁ : ∀ {p p' : MR.carrier} (f : p ⟶ p') (n : N.carrier),
      L.map ((cX.functor.functor.map f).app n) ≫ (i p' n).hom =
        (i p n).hom ≫ (z.map (R.map f)).app n := fun {p p'} f n => by
    have h₁ : L.map ((cX.functor.functor.map f).app n ≫ (cX.functor.functor.obj p').map (𝟙 n)) ≫
        (i p' n).hom = (i p n).hom ≫ (z.map (R.map f)).app n ≫ (z.obj (R.obj p')).map (𝟙 n) :=
      i₀ f (𝟙 n)
    simpa using h₁
  have i₂ : ∀ (p : MR.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      L.map ((cX.functor.functor.obj p).map g) ≫ (i p n').hom =
        (i p n).hom ≫ (z.obj (R.obj p)).map g := fun p {n n'} g => by
    have h₁ : L.map ((cX.functor.functor.map (𝟙 p)).app n ≫ (cX.functor.functor.obj p).map g) ≫
        (i p n').hom = (i p n).hom ≫ (z.map (R.map (𝟙 p))).app n ≫ (z.obj (R.obj p)).map g :=
      i₀ (𝟙 p) g
    simpa using h₁
  refine ⟨fun m b n => i ((cP.functor.functor.obj m).obj b) n ≪≫ (z.mapIso (ν m b)).app n,
    fun {m m'} f b n => ?_, fun m {b b'} g n => ?_, fun m b {n n'} h => ?_,
    fun m β b n => ?_, fun m b γ n => ?_, fun a m b n => ?_, fun m b n x => ?_⟩
  · simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (i₁ _ n), ← NatTrans.comp_app, ← z.map_comp, ν₁, z.map_comp, NatTrans.comp_app]
  · simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (i₁ _ n), ← NatTrans.comp_app, ← z.map_comp, ν₂, z.map_comp, NatTrans.comp_app]
  · simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% (i₂ _ h), (z.map (ν m b).hom).naturality h]
  · simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    refine (reassoc_of% (i₁ (cP.functor.balancing m β b).hom n)) _ |>.trans ?_
    rw [← NatTrans.comp_app, ← z.map_comp, νb, z.map_comp, NatTrans.comp_app]
  · let p := (cP.functor.functor.obj m).obj b
    have h₁ : L.map (cX.functor.balancing p γ n).hom ≫ (i p (γ ⊙ₗ n)).hom ≫
        (z.obj (R.obj p)).map (𝟙 (γ ⊙ₗ n)) =
      (i (p ⊙ᵣ γ) n).hom ≫ (z.map (δᵣ R p γ)).app n ≫
        (cZ.functor.balancing (R.obj p) γ n).hom := ib p γ n
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₁
    show L.map ((cX.functor.functor.map ((cP.rightLinear m).δᵣ b γ)).app n ≫
          (cX.functor.balancing p γ n).hom) ≫
        ((i p (γ ⊙ₗ n)).hom ≫ (z.map (ν m b).hom).app (γ ⊙ₗ n)) =
      ((i ((cP.functor.functor.obj m).obj (b ⊗ γ)) n).hom ≫
        (z.map (ν m (b ⊗ γ)).hom).app n) ≫
          (z.map (αᵣ m b γ).hom).app n ≫ (cZ.functor.balancing (m ⊙ᵣ b) γ n).hom
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₁, ← PrTensorLemmas.balancing_hom_naturality_left]
    refine (reassoc_of% (i₁ ((cP.rightLinear m).δᵣ b γ) n)) _ |>.trans ?_
    simp only [← NatTrans.comp_app_assoc, ← z.map_comp]
    refine Eq.trans ?_ (congrArg (fun w => (i ((cP.functor.functor.obj m).obj (b ⊗ γ)) n).hom ≫
      (z.map w).app n ≫ (cZ.functor.balancing (m ⊙ᵣ b) γ n).hom) (νr m b γ))
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rfl
  · let p := (cP.functor.functor.obj m).obj b
    have h₁ : L.map (δₗ (cX.functor.functor.flip.obj n) a p) ≫
        δₗ L a ((cX.functor.functor.obj p).obj n) ≫ a ⊴ₗ (i p n).hom =
      (i (a ⊙ₗ p) n).hom ≫ (z.map (δₗ R a p)).app n ≫ δₗ (z.flip.obj n) a (R.obj p) := il a p n
    have h₂ : δₗ (z.flip.obj n) a (R.obj p) ≫ a ⊴ₗ (z.map (ν m b).hom).app n =
        (z.map (a ⊴ₗ (ν m b).hom)).app n ≫ δₗ (z.flip.obj n) a (m ⊙ᵣ b) :=
      (δₗ_naturality_right (z.flip.obj n) a (ν m b).hom).symm
    show L.map ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj b) a m)).app n ≫
          δₗ (cX.functor.functor.flip.obj n) a p) ≫
        δₗ L a ((cX.functor.functor.obj p).obj n) ≫
          a ⊴ₗ ((i p n).hom ≫ (z.map (ν m b).hom).app n) =
      ((i ((cP.functor.functor.obj (a ⊙ₗ m)).obj b) n).hom ≫
        (z.map (ν (a ⊙ₗ m) b).hom).app n) ≫
          (z.map (middleAssocIso a m b).hom).app n ≫ δₗ (z.flip.obj n) a (m ⊙ᵣ b)
    simp only [Functor.map_comp, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h₁, h₂]
    refine (reassoc_of% (i₁ (δₗ (cP.functor.functor.flip.obj b) a m) n)) _ |>.trans ?_
    simp only [← NatTrans.comp_app_assoc, ← z.map_comp]
    exact congrArg (fun w => _ ≫ (z.map w).app n ≫ _) (νl a m b)
  · let p := (cP.functor.functor.obj m).obj b
    have h₁ : L.map (δᵣ (cX.functor.functor.obj p) n x) ≫
        δᵣ L ((cX.functor.functor.obj p).obj n) x ≫ (i p n).hom ⊵ᵣ x =
      (i p (n ⊙ᵣ x)).hom ≫ (z.obj (R.obj p)).map (𝟙 (n ⊙ᵣ x)) ≫
        δᵣ (z.obj (R.obj p)) n x := ir p n x
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h₁
    show L.map (δᵣ (cX.functor.functor.obj p) n x) ≫
        δᵣ L ((cX.functor.functor.obj p).obj n) x ≫
          ((i p n).hom ≫ (z.map (ν m b).hom).app n) ⊵ᵣ x =
      ((i p (n ⊙ᵣ x)).hom ≫ (z.map (ν m b).hom).app (n ⊙ᵣ x)) ≫ δᵣ (z.obj (m ⊙ᵣ b)) n x
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% h₁, ← cZ.bimoduleStructure.2.2.1 (ν m b).hom n x]

/-- The associativity equivalence followed by the left unit constraint on the second factor reads
triples as `(m ⊙ b) ⊠ n`. -/
theorem exists_reading_of_isLeftUnit {a : X ⟶ Y}
    (ha :
      letI : ∀ n : N.carrier, (cQ.functor.functor.flip.obj n).LeftLinear B.carrier := cQ.leftLinear
      letI : ∀ m : M.carrier, (cP.functor.functor.obj m).RightLinear B.carrier := cP.rightLinear
      TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor)
    {l : BimodCatB.Composite (BimodCatB.regular B) N N} (hl : IsLeftUnitBimodComposite l)
    {lam : RN ⟶ N} (hlam : BimodCatB.IsInducedFunctor cQ l (𝟙 (BimodCatB.regular B)) (𝟙 N) lam)
    {Mlam : Y ⟶ Z} (h : BimodCatB.IsInducedFunctor cY cZ (𝟙 M) lam Mlam) :
    ∃ T, IsTriangleReading cP cX cZ (a ≫ Mlam) T := by
  obtain ⟨ℓ, ℓ₁, ℓ₂, ℓb, ℓl, ℓr⟩ := exists_iso_of_isLeftUnit hl hlam
  obtain ⟨i', i₀, ib, il, ir⟩ := h
  obtain ⟨-, -, -, -, ψ', ψn, ψb, ψc, ψl, ψr⟩ := ha
  let a₀ := a.toBimoduleFunctor.toFunctor
  let L := Mlam.toBimoduleFunctor.toFunctor
  let Q := lam.toBimoduleFunctor.toFunctor
  let z := cZ.functor.functor
  let q : B.carrier → N.carrier → RN.carrier := fun b n => (cQ.functor.functor.obj b).obj n
  let x₀ : M.carrier → B.carrier → N.carrier → X.carrier := fun m b n =>
    (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n
  let i : ∀ (m : M.carrier) (r : RN.carrier),
      L.obj ((cY.functor.functor.obj m).obj r) ≅ (z.obj m).obj (Q.obj r) := i'
  let ψ : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      a₀.obj (x₀ m b n) ≅ (cY.functor.functor.obj m).obj (q b n) := ψ'
  have i₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (r : RN.carrier),
      L.map ((cY.functor.functor.map f).app r) ≫ (i m' r).hom =
        (i m r).hom ≫ (z.map f).app (Q.obj r) := fun {m m'} f r => by
    have h₁ : L.map ((cY.functor.functor.map f).app r ≫ (cY.functor.functor.obj m').map (𝟙 r)) ≫
        (i m' r).hom = (i m r).hom ≫ (z.map f).app (Q.obj r) ≫ (z.obj m').map (Q.map (𝟙 r)) :=
      i₀ f (𝟙 r)
    simpa using h₁
  have i₂ : ∀ (m : M.carrier) {r r' : RN.carrier} (g : r ⟶ r'),
      L.map ((cY.functor.functor.obj m).map g) ≫ (i m r').hom =
        (i m r).hom ≫ (z.obj m).map (Q.map g) := fun m {r r'} g => by
    have h₁ : L.map ((cY.functor.functor.map (𝟙 m)).app r ≫ (cY.functor.functor.obj m).map g) ≫
        (i m r').hom = (i m r).hom ≫ (z.map (𝟙 m)).app (Q.obj r) ≫ (z.obj m).map (Q.map g) :=
      i₀ (𝟙 m) g
    simpa using h₁
  have ψ₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (b : B.carrier) (n : N.carrier),
      a₀.map ((cX.functor.functor.map ((cP.functor.functor.map f).app b)).app n) ≫ (ψ m' b n).hom =
        (ψ m b n).hom ≫ (cY.functor.functor.map f).app (q b n) := fun {m m'} f b n => by
    have h₁ : a₀.map ((cX.functor.functor.map ((cP.functor.functor.map f).app b ≫
          (cP.functor.functor.obj m').map (𝟙 b))).app n ≫
        (cX.functor.functor.obj ((cP.functor.functor.obj m').obj b)).map (𝟙 n)) ≫ (ψ m' b n).hom =
      (ψ m b n).hom ≫ (cY.functor.functor.map f).app (q b n) ≫
        (cY.functor.functor.obj m').map ((cQ.functor.functor.map (𝟙 b)).app n ≫
          (cQ.functor.functor.obj b).map (𝟙 n)) := ψn f (𝟙 b) (𝟙 n)
    simpa [q] using h₁
  have ψ₂ : ∀ (m : M.carrier) {b b' : B.carrier} (g : b ⟶ b') (n : N.carrier),
      a₀.map ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app n) ≫
          (ψ m b' n).hom =
        (ψ m b n).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app n) :=
    fun m {b b'} g n => by
    have h₁ : a₀.map ((cX.functor.functor.map ((cP.functor.functor.map (𝟙 m)).app b ≫
          (cP.functor.functor.obj m).map g)).app n ≫
        (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b')).map (𝟙 n)) ≫ (ψ m b' n).hom =
      (ψ m b n).hom ≫ (cY.functor.functor.map (𝟙 m)).app (q b n) ≫
        (cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app n ≫
          (cQ.functor.functor.obj b').map (𝟙 n)) := ψn (𝟙 m) g (𝟙 n)
    simpa using h₁
  have ψ₃ : ∀ (m : M.carrier) (b : B.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      a₀.map ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).map g) ≫
          (ψ m b n').hom =
        (ψ m b n).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.obj b).map g) :=
    fun m b {n n'} g => by
    have h₁ : a₀.map ((cX.functor.functor.map ((cP.functor.functor.map (𝟙 m)).app b ≫
          (cP.functor.functor.obj m).map (𝟙 b))).app n ≫
        (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).map g) ≫ (ψ m b n').hom =
      (ψ m b n).hom ≫ (cY.functor.functor.map (𝟙 m)).app (q b n) ≫
        (cY.functor.functor.obj m).map ((cQ.functor.functor.map (𝟙 b)).app n ≫
          (cQ.functor.functor.obj b).map g) := ψn (𝟙 m) (𝟙 b) g
    simpa [q] using h₁
  let β := fun (m : M.carrier) (b : B.carrier) (n : N.carrier) => cZ.functor.balancing m b n
  have β₁ : ∀ {m m' : M.carrier} (f : m ⟶ m') (b : B.carrier) (n : N.carrier),
      (z.map f).app (b ⊙ₗ n) ≫ (β m' b n).inv = (β m b n).inv ≫ (z.map (f ⊵ᵣ b)).app n :=
    fun {m m'} f b n => by
    rw [Iso.comp_inv_eq, Category.assoc,
      PrTensorLemmas.balancing_hom_naturality_left cZ.functor f b n, Iso.inv_hom_id_assoc]
  have β₂ : ∀ (m : M.carrier) {b b' : B.carrier} (g : b ⟶ b') (n : N.carrier),
      (z.obj m).map (g ⊵ₗ n) ≫ (β m b' n).inv = (β m b n).inv ≫ (z.map (m ⊴ᵣ g)).app n :=
    fun m {b b'} g n => by
    have h₁ := cZ.functor.balancing_naturality (𝟙 m) g (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id] at h₁
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have β₃ : ∀ (m : M.carrier) (b : B.carrier) {n n' : N.carrier} (g : n ⟶ n'),
      (z.obj m).map (b ⊴ₗ g) ≫ (β m b n').inv = (β m b n).inv ≫ (z.obj (m ⊙ᵣ b)).map g :=
    fun m b {n n'} g => by
    have h₁ := cZ.functor.balancing_naturality (𝟙 m) (𝟙 b) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      MonoidalRightAction.id_actionHom, MonoidalLeftAction.id_actionHom,
      MonoidalRightAction.actionHomRight_id] at h₁
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  refine ⟨fun m b n => L.mapIso (ψ m b n) ≪≫ i m (q b n) ≪≫ (z.obj m).mapIso (ℓ b n) ≪≫
    (β m b n).symm, fun {m m'} f b n => ?_, fun m {b b'} g n => ?_, fun m b {n n'} g => ?_,
    fun m γ b n => ?_, fun m b γ n => ?_, fun α m b n => ?_, fun m b n x => ?_⟩
  · show L.map (a₀.map ((cX.functor.functor.map ((cP.functor.functor.map f).app b)).app n)) ≫
        (L.map (ψ m' b n).hom ≫ (i m' (q b n)).hom ≫ (z.obj m').map (ℓ b n).hom ≫
          (β m' b n).inv) =
      (L.map (ψ m b n).hom ≫ (i m (q b n)).hom ≫ (z.obj m).map (ℓ b n).hom ≫ (β m b n).inv) ≫
        (z.map (f ⊵ᵣ b)).app n
    rw [← L.map_comp_assoc, ψ₁, L.map_comp, Category.assoc, reassoc_of% (i₁ f (q b n))]
    simp only [Category.assoc]
    rw [← β₁, ← reassoc_of% ((z.map f).naturality (ℓ b n).hom)]
  · show L.map (a₀.map ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app n)) ≫
        (L.map (ψ m b' n).hom ≫ (i m (q b' n)).hom ≫ (z.obj m).map (ℓ b' n).hom ≫
          (β m b' n).inv) =
      (L.map (ψ m b n).hom ≫ (i m (q b n)).hom ≫ (z.obj m).map (ℓ b n).hom ≫ (β m b n).inv) ≫
        (z.map (m ⊴ᵣ g)).app n
    rw [← L.map_comp_assoc, ψ₂, L.map_comp, Category.assoc]
    simp only [Category.assoc]
    rw [reassoc_of% (i₂ m ((cQ.functor.functor.map g).app n)), ← β₂, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ℓ₁]
  · show L.map (a₀.map ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).map g)) ≫
        (L.map (ψ m b n').hom ≫ (i m (q b n')).hom ≫ (z.obj m).map (ℓ b n').hom ≫
          (β m b n').inv) =
      (L.map (ψ m b n).hom ≫ (i m (q b n)).hom ≫ (z.obj m).map (ℓ b n).hom ≫ (β m b n).inv) ≫
        (z.obj (m ⊙ᵣ b)).map g
    rw [← L.map_comp_assoc, ψ₃, L.map_comp, Category.assoc]
    simp only [Category.assoc]
    rw [reassoc_of% (i₂ m ((cQ.functor.functor.obj b).map g)), ← β₃, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, ℓ₂]
  · -- the balancing over the regular bimodule category
    have h₁ : a₀.map ((cX.functor.functor.map (cP.functor.balancing m γ b).hom).app n) ≫
        (ψ m (γ ⊗ b) n).hom ≫ (cY.functor.functor.obj m).map ((cQ.leftLinear n).δₗ γ b) =
      (ψ (m ⊙ᵣ γ) b n).hom ≫ (cY.functor.balancing m γ (q b n)).hom := ψb m γ b n
    have h₂ : L.map (cY.functor.balancing m γ (q b n)).hom ≫ (i m (γ ⊙ₗ q b n)).hom ≫
        (z.obj m).map (δₗ Q γ (q b n)) =
      (i (m ⊙ᵣ γ) (q b n)).hom ≫ (β m γ (Q.obj (q b n))).hom := by
      have h : L.map (cY.functor.balancing m γ (q b n)).hom ≫ (i m (γ ⊙ₗ q b n)).hom ≫
          (z.obj m).map (δₗ Q γ (q b n)) =
        (i (m ⊙ᵣ γ) (q b n)).hom ≫ (z.map (𝟙 (m ⊙ᵣ γ))).app (Q.obj (q b n)) ≫
          (β m γ (Q.obj (q b n))).hom := ib m γ (q b n)
      simpa using h
    have h₃ : (ℓ (γ ⊗ b) n).hom = Q.map ((cQ.leftLinear n).δₗ γ b) ≫ δₗ Q γ (q b n) ≫
        γ ⊴ₗ (ℓ b n).hom ≫ (αₗ γ b n).inv := by
      rw [reassoc_of% (ℓl γ b n), Iso.hom_inv_id, Category.comp_id]
    have h₄ : (β m γ (b ⊙ₗ n)).hom ≫ (z.obj m).map (αₗ γ b n).inv ≫ (β m (γ ⊗ b) n).inv =
        (β (m ⊙ᵣ γ) b n).inv ≫ (z.map (αᵣ m γ b).inv).app n := by
      have hp : (z.map (αᵣ m γ b).hom).app n ≫ (β (m ⊙ᵣ γ) b n).hom ≫ (β m γ (b ⊙ₗ n)).hom =
          (β m (γ ⊗ b) n).hom ≫ (z.obj m).map (αₗ γ b n).hom := cZ.functor.pentagon m γ b n
      rw [← cancel_epi ((β (m ⊙ᵣ γ) b n).hom),
        ← cancel_epi ((z.map (αᵣ m γ b).hom).app n), reassoc_of% hp,
        ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id, Iso.hom_inv_id_assoc]
      rw [← NatTrans.comp_app, ← z.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      rfl
    show L.map (a₀.map ((cX.functor.functor.map (cP.functor.balancing m γ b).hom).app n)) ≫
        (L.map (ψ m (γ ⊗ b) n).hom ≫ (i m (q (γ ⊗ b) n)).hom ≫
          (z.obj m).map (ℓ (γ ⊗ b) n).hom ≫ (β m (γ ⊗ b) n).inv) =
      (L.map (ψ (m ⊙ᵣ γ) b n).hom ≫ (i (m ⊙ᵣ γ) (q b n)).hom ≫
          (z.obj (m ⊙ᵣ γ)).map (ℓ b n).hom ≫ (β (m ⊙ᵣ γ) b n).inv) ≫
        (z.map (αᵣ m γ b).inv).app n
    have h₅ : L.map (ψ m (γ ⊗ b) n).hom ≫ (i m (q (γ ⊗ b) n)).hom ≫
        (z.obj m).map (Q.map ((cQ.leftLinear n).δₗ γ b)) =
      L.map ((ψ m (γ ⊗ b) n).hom ≫ (cY.functor.functor.obj m).map ((cQ.leftLinear n).δₗ γ b)) ≫
        (i m (γ ⊙ₗ q b n)).hom := by
      rw [L.map_comp, Category.assoc]
      exact congrArg (L.map (ψ m (γ ⊗ b) n).hom ≫ ·)
        (i₂ m ((cQ.leftLinear n).δₗ γ b)).symm
    have h₆ : (β m γ (Q.obj (q b n))).hom ≫ (z.obj m).map (γ ⊴ₗ (ℓ b n).hom) =
        (z.obj (m ⊙ᵣ γ)).map (ℓ b n).hom ≫ (β m γ (b ⊙ₗ n)).hom := by
      rw [← Iso.comp_inv_eq, Category.assoc, β₃, Iso.hom_inv_id_assoc]
    rw [h₃]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₅, ← L.map_comp_assoc, h₁, L.map_comp, Category.assoc, reassoc_of% h₂,
      reassoc_of% h₆, h₄]
  · -- the balancing over the middle category of the second composite
    have h₁ : a₀.map ((cX.functor.functor.map ((cP.rightLinear m).δᵣ b γ)).app n ≫
          (cX.functor.balancing ((cP.functor.functor.obj m).obj b) γ n).hom) ≫
        (ψ m b (γ ⊙ₗ n)).hom =
      (ψ m (b ⊗ γ) n).hom ≫ (cY.functor.functor.obj m).map (cQ.functor.balancing b γ n).hom :=
      ψc m b γ n
    have h₂ : (z.obj m).map (Q.map (cQ.functor.balancing b γ n).hom) ≫
        (z.obj m).map (ℓ b (γ ⊙ₗ n)).hom =
      (z.obj m).map (ℓ (b ⊗ γ) n).hom ≫ (z.obj m).map (αₗ b γ n).hom := by
      rw [← Functor.map_comp, ← Functor.map_comp, ℓb]
    have h₃ : (z.obj m).map (αₗ b γ n).hom ≫ (β m b (γ ⊙ₗ n)).inv =
        (β m (b ⊗ γ) n).inv ≫ (z.map (αᵣ m b γ).hom).app n ≫ (β (m ⊙ᵣ b) γ n).hom := by
      have hp : (z.map (αᵣ m b γ).hom).app n ≫ (β (m ⊙ᵣ b) γ n).hom ≫ (β m b (γ ⊙ₗ n)).hom =
          (β m (b ⊗ γ) n).hom ≫ (z.obj m).map (αₗ b γ n).hom := cZ.functor.pentagon m b γ n
      rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hp, Iso.inv_hom_id_assoc]
    show L.map (a₀.map ((cX.functor.functor.map ((cP.rightLinear m).δᵣ b γ)).app n ≫
          (cX.functor.balancing ((cP.functor.functor.obj m).obj b) γ n).hom)) ≫
        (L.map (ψ m b (γ ⊙ₗ n)).hom ≫ (i m (q b (γ ⊙ₗ n))).hom ≫
          (z.obj m).map (ℓ b (γ ⊙ₗ n)).hom ≫ (β m b (γ ⊙ₗ n)).inv) =
      (L.map (ψ m (b ⊗ γ) n).hom ≫ (i m (q (b ⊗ γ) n)).hom ≫
          (z.obj m).map (ℓ (b ⊗ γ) n).hom ≫ (β m (b ⊗ γ) n).inv) ≫
        (z.map (αᵣ m b γ).hom).app n ≫ (β (m ⊙ᵣ b) γ n).hom
    rw [← L.map_comp_assoc, h₁, L.map_comp, Category.assoc]
    refine (congrArg (L.map (ψ m (b ⊗ γ) n).hom ≫ ·)
      ((reassoc_of% (i₂ m (cQ.functor.balancing b γ n).hom)) _)).trans ?_
    simp only [Category.assoc]
    rw [reassoc_of% h₂, h₃]
    rfl
  · -- the left action
    have h₁ : a₀.map ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj b) α m)).app n ≫
          δₗ (cX.functor.functor.flip.obj n) α ((cP.functor.functor.obj m).obj b)) ≫
        δₗ a₀ α (x₀ m b n) ≫ α ⊴ₗ (ψ m b n).hom =
      (ψ (α ⊙ₗ m) b n).hom ≫ δₗ (cY.functor.functor.flip.obj (q b n)) α m := ψl α m b n
    have h₂ : L.map (δₗ (cY.functor.functor.flip.obj (q b n)) α m) ≫
        δₗ L α ((cY.functor.functor.obj m).obj (q b n)) ≫ α ⊴ₗ (i m (q b n)).hom =
      (i (α ⊙ₗ m) (q b n)).hom ≫ δₗ (z.flip.obj (Q.obj (q b n))) α m := by
      have h : L.map (δₗ (cY.functor.functor.flip.obj (q b n)) α m) ≫
          δₗ L α ((cY.functor.functor.obj m).obj (q b n)) ≫ α ⊴ₗ (i m (q b n)).hom =
        (i (α ⊙ₗ m) (q b n)).hom ≫ (z.map (𝟙 (α ⊙ₗ m))).app (Q.obj (q b n)) ≫
          δₗ (z.flip.obj (Q.obj (q b n))) α m := il α m (q b n)
      simpa using h
    have h₃ : δₗ (z.flip.obj (Q.obj (q b n))) α m ≫ α ⊴ₗ (z.obj m).map (ℓ b n).hom =
        (z.obj (α ⊙ₗ m)).map (ℓ b n).hom ≫ δₗ (z.flip.obj (b ⊙ₗ n)) α m :=
      (cZ.bimoduleStructure.2.1 α m (ℓ b n).hom).symm
    have h₄ : δₗ (z.flip.obj (b ⊙ₗ n)) α m ≫ α ⊴ₗ (β m b n).inv =
        (β (α ⊙ₗ m) b n).inv ≫ (z.map (middleAssocIso α m b).hom).app n ≫
          δₗ (z.flip.obj n) α (m ⊙ᵣ b) := by
      rw [← cancel_epi (β (α ⊙ₗ m) b n).hom, Iso.hom_inv_id_assoc]
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ α ⊴ₗ (β m b n).inv) (cZ.bimoduleStructure.2.2.2.2.1 α m b n))).trans ?_
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    show L.map (a₀.map ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj b) α m)).app n ≫
          δₗ (cX.functor.functor.flip.obj n) α ((cP.functor.functor.obj m).obj b))) ≫
        (L.map (δₗ a₀ α (x₀ m b n)) ≫ δₗ L α (a₀.obj (x₀ m b n))) ≫
          α ⊴ₗ (L.map (ψ m b n).hom ≫ (i m (q b n)).hom ≫ (z.obj m).map (ℓ b n).hom ≫
            (β m b n).inv) =
      (L.map (ψ (α ⊙ₗ m) b n).hom ≫ (i (α ⊙ₗ m) (q b n)).hom ≫
          (z.obj (α ⊙ₗ m)).map (ℓ b n).hom ≫ (β (α ⊙ₗ m) b n).inv) ≫
        (z.map (middleAssocIso α m b).hom).app n ≫ δₗ (z.flip.obj n) α (m ⊙ᵣ b)
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← δₗ_naturality_right_assoc, ← L.map_comp_assoc, ← L.map_comp_assoc, Category.assoc, h₁,
      L.map_comp, Category.assoc, reassoc_of% h₂, reassoc_of% h₃, h₄]
  · -- the right action
    have h₁ : a₀.map (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)) n x) ≫
        δᵣ a₀ (x₀ m b n) x ≫ (ψ m b n).hom ⊵ᵣ x =
      (ψ m b (n ⊙ᵣ x)).hom ≫ (cY.functor.functor.obj m).map (δᵣ (cQ.functor.functor.obj b) n x) ≫
        δᵣ (cY.functor.functor.obj m) (q b n) x := ψr m b n x
    have h₂ : L.map (δᵣ (cY.functor.functor.obj m) (q b n) x) ≫
        δᵣ L ((cY.functor.functor.obj m).obj (q b n)) x ≫ (i m (q b n)).hom ⊵ᵣ x =
      (i m (q b n ⊙ᵣ x)).hom ≫ (z.obj m).map (δᵣ Q (q b n) x) ≫
        δᵣ (z.obj m) (Q.obj (q b n)) x := ir m (q b n) x
    have h₃ : δᵣ (z.obj m) (Q.obj (q b n)) x ≫ (z.obj m).map (ℓ b n).hom ⊵ᵣ x =
        (z.obj m).map ((ℓ b n).hom ⊵ᵣ x) ≫ δᵣ (z.obj m) (b ⊙ₗ n) x :=
      (δᵣ_naturality_left (z.obj m) (ℓ b n).hom x).symm
    have h₄ : (z.obj m).map (middleAssocIso b n x).inv ≫ δᵣ (z.obj m) (b ⊙ₗ n) x ≫
        (β m b n).inv ⊵ᵣ x =
      (β m b (n ⊙ᵣ x)).inv ≫ δᵣ (z.obj (m ⊙ᵣ b)) n x := by
      rw [← cancel_epi (β m b (n ⊙ᵣ x)).hom, Iso.hom_inv_id_assoc]
      refine ((reassoc_of% (cZ.bimoduleStructure.2.2.2.2.2 m b n x)) _).trans ?_
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
        MonoidalRightAction.id_actionHomLeft]
      exact Category.comp_id _
    have h₅ : (z.obj m).map (Q.map (δᵣ (cQ.functor.functor.obj b) n x)) ≫
        (z.obj m).map (δᵣ Q (q b n) x) ≫ (z.obj m).map ((ℓ b n).hom ⊵ᵣ x) =
      (z.obj m).map (ℓ b (n ⊙ᵣ x)).hom ≫ (z.obj m).map (middleAssocIso b n x).inv := by
      simp only [← Functor.map_comp]
      exact congrArg (z.obj m).map (ℓr b n x)
    show L.map (a₀.map (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)) n x)) ≫
        (L.map (δᵣ a₀ (x₀ m b n) x) ≫ δᵣ L (a₀.obj (x₀ m b n)) x) ≫
          (L.map (ψ m b n).hom ≫ (i m (q b n)).hom ≫ (z.obj m).map (ℓ b n).hom ≫
            (β m b n).inv) ⊵ᵣ x =
      (L.map (ψ m b (n ⊙ᵣ x)).hom ≫ (i m (q b (n ⊙ᵣ x))).hom ≫
          (z.obj m).map (ℓ b (n ⊙ᵣ x)).hom ≫ (β m b (n ⊙ᵣ x)).inv) ≫
        δᵣ (z.obj (m ⊙ᵣ b)) n x
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [← δᵣ_naturality_left_assoc, ← L.map_comp_assoc, ← L.map_comp_assoc, Category.assoc, h₁,
      L.map_comp, L.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h₂, reassoc_of% h₃]
    refine (congrArg (L.map (ψ m b (n ⊙ᵣ x)).hom ≫ ·)
      ((reassoc_of% (i₂ m (δᵣ (cQ.functor.functor.obj b) n x))) _)).trans ?_
    rw [reassoc_of% h₅, h₄]

/-- Two functors read on triples in the same way are isomorphic. -/
theorem nonempty_iso_of_readings {H H' : X ⟶ Z}
    {T : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      H.toBimoduleFunctor.toFunctor.obj
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n) ≅
        (cZ.functor.functor.obj (m ⊙ᵣ b)).obj n}
    (hT : IsTriangleReading cP cX cZ H T)
    {T' : ∀ (m : M.carrier) (b : B.carrier) (n : N.carrier),
      H'.toBimoduleFunctor.toFunctor.obj
          ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj b)).obj n) ≅
        (cZ.functor.functor.obj (m ⊙ᵣ b)).obj n}
    (hT' : IsTriangleReading cP cX cZ H' T') : Nonempty (H ≅ H') := by
  have glue : ∀ {U U' : Z.carrier} {W W' : Z.carrier} {V V' : Z.carrier} {u : U ⟶ U'}
      {v : V ⟶ V'} {w : W ⟶ W'} {t : U ≅ W} {s : U' ≅ W'} {t' : V ≅ W} {s' : V' ≅ W'},
      u ≫ s.hom = t.hom ≫ w → v ≫ s'.hom = t'.hom ≫ w →
        u ≫ (s ≪≫ s'.symm).hom = (t ≪≫ t'.symm).hom ≫ v := by
    intro U U' W W' V V' u v w t s t' s' h h'
    have h'' : t'.inv ≫ v = w ≫ s'.inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% h', Iso.hom_inv_id, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% h, h'']
  refine nonempty_iso_of_triples cP cX H H' (fun m b n => T m b n ≪≫ (T' m b n).symm)
    (fun f b n => glue (hT.natural_fst f b n) (hT'.natural_fst f b n))
    (fun m _ _ g n => glue (hT.natural_snd m g n) (hT'.natural_snd m g n))
    (fun m b _ _ g => glue (hT.natural_thd m b g) (hT'.natural_thd m b g))
    (fun m β b n => glue (hT.balancing_fst m β b n) (hT'.balancing_fst m β b n))
    (fun m b γ n => glue (hT.balancing_snd m b γ n) (hT'.balancing_snd m b γ n))
    (fun α m b n => ?_) (fun m b n x => ?_)
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      MonoidalLeftAction.actionHomRight_comp]
    refine ((reassoc_of% (hT.left α m b n)) _).trans (congrArg (_ ≫ ·) ?_)
    refine (Iso.eq_inv_comp _).2 (((reassoc_of% (hT'.left α m b n)) _).symm.trans ?_)
    rw [← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  · simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      MonoidalRightAction.comp_actionHomLeft]
    refine ((reassoc_of% (hT.right m b n x)) _).trans (congrArg (_ ≫ ·) ?_)
    refine (Iso.eq_inv_comp _).2 (((reassoc_of% (hT'.right m b n x)) _).symm.trans ?_)
    rw [← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft]
    exact congrArg (_ ≫ ·) (Category.comp_id _)

variable (cP cX cQ cY cZ) in
/-- The triangle: the associativity equivalence followed by the left unit constraint on the second
factor is the right unit constraint on the first factor. -/
theorem nonempty_iso_bimodAssociator_triangle {a : X ⟶ Y}
    (ha :
      letI : ∀ n : N.carrier, (cQ.functor.functor.flip.obj n).LeftLinear B.carrier := cQ.leftLinear
      letI : ∀ m : M.carrier, (cP.functor.functor.obj m).RightLinear B.carrier := cP.rightLinear
      TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor)
    {r : BimodCatB.Composite M (BimodCatB.regular B) M}
    {l : BimodCatB.Composite (BimodCatB.regular B) N N}
    (hr : IsRightUnitBimodComposite r) (hl : IsLeftUnitBimodComposite l)
    {ρ : MR ⟶ M} {lam : RN ⟶ N} {ρN : X ⟶ Z} {Mlam : Y ⟶ Z}
    (hρ : BimodCatB.IsInducedFunctor cP r (𝟙 M) (𝟙 (BimodCatB.regular B)) ρ)
    (hlam : BimodCatB.IsInducedFunctor cQ l (𝟙 (BimodCatB.regular B)) (𝟙 N) lam)
    (h₁ : BimodCatB.IsInducedFunctor cX cZ ρ (𝟙 N) ρN)
    (h₂ : BimodCatB.IsInducedFunctor cY cZ (𝟙 M) lam Mlam) : Nonempty (a ≫ Mlam ≅ ρN) := by
  obtain ⟨T, hT⟩ := exists_reading_of_isLeftUnit ha hl hlam h₂
  obtain ⟨T', hT'⟩ := exists_reading_of_isRightUnit hr hρ h₁
  exact nonempty_iso_of_readings hT hT'

end readings

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M MR : CenteredBimod C D}
  {N RN : CenteredBimod D E} {X Y Z : CenteredBimod C E}

/-- The triangle for centered bimodule categories: the associativity equivalence followed by the
left unit constraint on the second factor is the right unit constraint on the first factor. -/
theorem nonempty_iso_associator_triangle
    (cP : CenteredBimod.Composite M (CenteredBimod.regular D) MR)
    (cX : CenteredBimod.Composite MR N X)
    (cQ : CenteredBimod.Composite (CenteredBimod.regular D) N RN)
    (cY : CenteredBimod.Composite M RN Y) (cZ : CenteredBimod.Composite M N Z)
    {a : X ⟶ Y} (ha : TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
      cQ.toComposite.functor cY.toComposite.functor a.toHom.toBimoduleFunctor)
    {r : BimodCatB.Composite M.toBimodCatB (BimodCatB.regular D.toTensCat) M.toBimodCatB}
    {l : BimodCatB.Composite (BimodCatB.regular D.toTensCat) N.toBimodCatB N.toBimodCatB}
    (hr : IsRightUnitBimodComposite r) (hl : IsLeftUnitBimodComposite l)
    {ρ : MR ⟶ M} {lam : RN ⟶ N} {ρN : X ⟶ Z} {Mlam : Y ⟶ Z}
    (hρ : BimodCatB.IsInducedFunctor cP.toComposite r (𝟙 M.toBimodCatB)
      (𝟙 (BimodCatB.regular D.toTensCat)) ρ.toHom)
    (hlam : BimodCatB.IsInducedFunctor cQ.toComposite l (𝟙 (BimodCatB.regular D.toTensCat))
      (𝟙 N.toBimodCatB) lam.toHom)
    (h₁ : CenteredBimod.IsInducedFunctor cX cZ ρ (𝟙 N) ρN)
    (h₂ : CenteredBimod.IsInducedFunctor cY cZ (𝟙 M) lam Mlam) :
    Nonempty (a ≫ Mlam ≅ ρN) := by
  obtain ⟨η⟩ := nonempty_iso_bimodAssociator_triangle cP.toComposite cX.toComposite cQ.toComposite
    cY.toComposite cZ.toComposite ha hr hl hρ hlam h₁ h₂
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

end BraidedDualizability.TwoCells
