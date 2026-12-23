/-
Splittings of monads through adjunctions with split counits are Eilenberg–Moore objects.
-/
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.AdjunctionAlgebra
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.SplitCounit
import Canon.Lemmas.CategoryTheory.Bicategory.RelativeComposition
import Mathlib.CategoryTheory.Retract

/-!
# Eilenberg–Moore objects from split counits

Let an adjunction `l ⊣ r` split the monad `q` on `a` through `b`, and let its counit have a section.
Then the 1-morphisms to `b` are the modules over `q`. Conversely, where the modules over a separable
monad are 1-morphisms to `b`, the identity of `b` is a retract of a composite through `a`.

## Main definitions and results

* `CategoryTheory.Bicategory.MonadLMod.free`, `CategoryTheory.Bicategory.MonadLMod.action`: free
  modules and the action as a map from one.
* `CategoryTheory.Bicategory.MonadLMod.exists_retract_id`: the retract.
* `CategoryTheory.Bicategory.MonadSplitting.isEilenbergMoore_rightModule`: the modules over `q`.
* `CategoryTheory.Bicategory.MonadSplitting.exists_of_adjunction`: an adjunction with split counit
  splits its monad, and this is separable.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {q : a ⟶ a} [MonObj q]

namespace MonadLMod

/-- An isomorphism of modules. -/
@[simps]
def isoMk {M N : MonadLMod c q} (e : M.X ≅ N.X) (h : M.actCod ≫ e.hom = e.hom ▷ q ≫ N.actCod) :
    M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    rw [← cancel_epi (e.hom ▷ q), ← comp_whiskerRight_assoc, e.hom_inv_id, ← reassoc_of% h]
    simp⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

variable (c q) in
/-- The underlying 1-morphisms. -/
@[simps]
def forget : MonadLMod c q ⥤ (c ⟶ a) where
  obj N := N.X
  map θ := θ.hom

/-- Composition with a composite, when the composite with its second factor is known. -/
@[simps!]
def compIso {d : B} {N : MonadLMod b q} {g : c ⟶ b} {L : MonadLMod c q}
    (φ : (N.compFunctor c).obj g ≅ L) (f : d ⟶ c) :
    (N.compFunctor d).obj (f ≫ g) ≅ (L.compFunctor d).obj f :=
  isoMk (α_ f g N.X ≪≫ whiskerLeftIso f ((forget c q).mapIso φ)) (by
    have h : ((α_ g N.X q).hom ≫ g ◁ N.actCod) ≫ φ.hom.hom = φ.hom.hom ▷ q ≫ L.actCod :=
      φ.hom.comm
    change ((α_ (f ≫ g) N.X q).hom ≫ (f ≫ g) ◁ N.actCod) ≫ (α_ f g N.X).hom ≫ f ◁ φ.hom.hom =
      ((α_ f g N.X).hom ≫ f ◁ φ.hom.hom) ▷ q ≫ (α_ f L.X q).hom ≫ f ◁ L.actCod
    calc _ = (α_ f g N.X).hom ▷ q ≫ (α_ f (g ≫ N.X) q).hom ≫
          f ◁ (((α_ g N.X q).hom ≫ g ◁ N.actCod) ≫ φ.hom.hom) := by bicategory
      _ = _ := by rw [h]; bicategory)

variable (q) in
/-- The free module on a 1-morphism. -/
@[simps]
def free (f : c ⟶ a) : MonadLMod c q where
  X := f ≫ q
  actCod := (α_ f q q).hom ≫ f ◁ monadMul q
  actCod_one := by
    have h : q ◁ monadUnit q ≫ monadMul q = (ρ_ q).hom := MonObj.mul_one q
    have h' : (f ≫ q) ◁ monadUnit q ≫ (α_ f q q).hom ≫ f ◁ monadMul q =
        (α_ f q (𝟙 a)).hom ≫ f ◁ (q ◁ monadUnit q ≫ monadMul q) := by bicategory
    rw [h', h]
    simp
  actCod_assoc := by
    have h : monadMul q ▷ q ≫ monadMul q = (α_ q q q).hom ≫ q ◁ monadMul q ≫ monadMul q :=
      MonObj.mul_assoc q
    calc _ = (α_ f q (q ≫ q)).hom ≫ f ◁ (α_ q q q).inv ≫
          f ◁ ((α_ q q q).hom ≫ q ◁ monadMul q ≫ monadMul q) := by bicategory
      _ = _ := by rw [← h]; bicategory

section Separable

variable (N : MonadLMod c q) (Δ : SeparabilitySection q)

/-- The action, as a map of modules. -/
@[simps]
def action : free q N.X ⟶ N where
  hom := N.actCod
  comm := by
    change ((α_ N.X q q).hom ≫ N.X ◁ monadMul q) ≫ N.actCod = N.actCod ▷ q ≫ N.actCod
    rw [Category.assoc, N.actCod_assoc, Iso.hom_inv_id_assoc]

/-- The section of the action. -/
@[simps]
def actionSection : N ⟶ free q N.X where
  hom := (ρ_ N.X).inv ≫ N.X ◁ (monadUnit q ≫ Δ.sec) ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q
  comm := by
    have h₁ := Δ.whiskerLeft_unit_sec
    have h₂ := Δ.unit_whiskerRight_sec
    let s : N.X ⟶ N.X ≫ q :=
      (ρ_ N.X).inv ≫ N.X ◁ (monadUnit q ≫ Δ.sec) ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q
    have h₃ : N.actCod ≫ s = N.X ◁ Δ.sec ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q := by
      calc _ = (ρ_ (N.X ≫ q)).inv ≫ (N.actCod ▷ 𝟙 a ≫ N.X ◁ (monadUnit q ≫ Δ.sec)) ≫
            (α_ N.X q q).inv ≫ N.actCod ▷ q := by simp [s]
        _ = 𝟙 _ ⊗≫ (N.X ≫ q) ◁ (monadUnit q ≫ Δ.sec) ⊗≫
            ((α_ N.X q q).hom ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q ≫ N.actCod) ▷ q := by
          rw [← whisker_exchange]
          bicategory
        _ = 𝟙 _ ⊗≫ N.X ◁ (q ◁ monadUnit q ≫ q ◁ Δ.sec ≫ (α_ q q q).inv ≫ monadMul q ▷ q) ⊗≫
            N.actCod ▷ q := by
          rw [← N.actCod_assoc]
          bicategory
        _ = _ := by
          rw [h₁]
          bicategory
    have h₄ : s ▷ q ≫ (α_ N.X q q).hom ≫ N.X ◁ monadMul q =
        N.X ◁ Δ.sec ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q := by
      calc _ = 𝟙 _ ⊗≫ N.X ◁ (monadUnit q ≫ Δ.sec) ▷ q ⊗≫
            (N.actCod ▷ (q ≫ q) ≫ N.X ◁ monadMul q) := by simp only [s]; bicategory
        _ = 𝟙 _ ⊗≫ N.X ◁ (monadUnit q ▷ q ≫ Δ.sec ▷ q ≫ (α_ q q q).hom ≫ q ◁ monadMul q) ⊗≫
            N.actCod ▷ q := by
          rw [← whisker_exchange]
          bicategory
        _ = _ := by
          rw [h₂]
          bicategory
    exact h₃.trans h₄.symm

theorem actionSection_action : N.actionSection Δ ≫ N.action = 𝟙 N := Hom.ext (by
  change ((ρ_ N.X).inv ≫ N.X ◁ (monadUnit q ≫ Δ.sec) ≫ (α_ N.X q q).inv ≫ N.actCod ▷ q) ≫
    N.actCod = 𝟙 N.X
  simp only [Category.assoc]
  rw [← N.actCod_assoc, ← Bicategory.whiskerLeft_comp_assoc, Category.assoc, Δ.sec_mul,
    Category.comp_id, N.actCod_one])

end Separable

/-- Let 1-morphisms to `b` be determined, with the 2-morphisms between them, as modules over a
separable monad. If one of them gives the monad itself, then the identity of `b` is a retract of a
composite through it. -/
theorem exists_retract_id (N : MonadLMod b q) [(N.compFunctor b).Full] [(N.compFunctor b).Faithful]
    (Δ : SeparabilitySection q) {p : a ⟶ b} (φ : (N.compFunctor a).obj p ≅ free q (𝟙 a)) :
    Nonempty (Retract (𝟙 b) (N.X ≫ p)) := by
  let e : (N.compFunctor b).obj (𝟙 b) ≅ N := isoMk (λ_ N.X) (by
    change ((α_ (𝟙 b) N.X q).hom ≫ 𝟙 b ◁ N.actCod) ≫ (λ_ N.X).hom = (λ_ N.X).hom ▷ q ≫ N.actCod
    bicategory)
  let e' : ((free q (𝟙 a)).compFunctor b).obj N.X ≅ free q N.X :=
    isoMk (whiskerLeftIso N.X (λ_ q)) (by
      change ((α_ N.X (𝟙 a ≫ q) q).hom ≫ N.X ◁ ((α_ (𝟙 a) q q).hom ≫ 𝟙 a ◁ monadMul q)) ≫
        N.X ◁ (λ_ q).hom = (N.X ◁ (λ_ q).hom) ▷ q ≫ (α_ N.X q q).hom ≫ N.X ◁ monadMul q
      bicategory)
  let ψ := compIso φ N.X ≪≫ e'
  let s := e.hom ≫ N.actionSection Δ ≫ ψ.inv
  let t := ψ.hom ≫ N.action ≫ e.inv
  have h : s ≫ t = 𝟙 _ := by
    simp only [s, t, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% (N.actionSection_action Δ), Iso.hom_inv_id]
  exact ⟨⟨(N.compFunctor b).preimage s, (N.compFunctor b).preimage t,
    (N.compFunctor b).map_injective (by simp [h])⟩⟩

end MonadLMod

namespace MonadSplitting

open SplitAlgebra

variable {l : a ⟶ b} {r : b ⟶ a}

omit [MonObj q] in
/-- An adjunction with split counit splits its monad, which is separable. -/
theorem exists_of_adjunction (adj : Bicategory.Adjunction l r) {s : 𝟙 b ⟶ r ≫ l}
    (hs : s ≫ adj.counit = 𝟙 _) : ∃ (_ : MonObj (l ≫ r)) (S : MonadSplitting (l ≫ r) l r),
      S.adj = adj ∧ IsSeparableMonad (l ≫ r) := by
  obtain ⟨S, hS⟩ := exists_monadSplitting_of_iso adj (Iso.refl (adjunctionAlgebra adj))
  exact ⟨monadOfAlgebra (adjunctionAlgebra adj), S, hS,
    isSeparableMonad_monadOfAlgebra (isSeparableAlgebra_adjunctionAlgebra adj hs)⟩

variable (S : MonadSplitting q l r)

/-- The free modules are the composites with the left adjoint. -/
def freeIso (f : c ⟶ a) : ((rightModule S).compFunctor c).obj (f ≫ l) ≅ MonadLMod.free q f :=
  MonadLMod.isoMk (α_ f l r ≪≫ whiskerLeftIso f S.ψ) (by
    have h := whiskerLeft_actCod S
    change ((α_ (f ≫ l) r q).hom ≫ (f ≫ l) ◁ (rightModule S).actCod) ≫
        (α_ f l r).hom ≫ f ◁ S.ψ.hom =
      ((α_ f l r).hom ≫ f ◁ S.ψ.hom) ▷ q ≫ (α_ f q q).hom ≫ f ◁ monadMul q
    calc _ = (α_ f l r).hom ▷ q ≫ (α_ f (l ≫ r) q).hom ≫
          f ◁ ((α_ l r q).hom ≫ l ◁ (rightModule S).actCod ≫ S.ψ.hom) := by bicategory
      _ = _ := by rw [h]; bicategory)

theorem rightAct_eq (f : c ⟶ b) : rightAct S.adj.counit f =
    (f ≫ r) ◁ S.ψ.hom ≫ (α_ f r q).hom ≫ f ◁ (rightModule S).actCod := by
  change _ = (f ≫ r) ◁ S.ψ.hom ≫ (α_ f r q).hom ≫ f ◁ (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫
    S.adj.counit ▷ r ≫ (λ_ r).hom)
  rw [rightAct, Bicategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
  bicategory

variable {s : 𝟙 b ⟶ r ≫ l} (hs : s ≫ S.adj.counit = 𝟙 _)

include hs

theorem faithful_compFunctor : ((rightModule S).compFunctor c).Faithful where
  map_injective h := eq_of_whiskerRight_eq_of_counit hs (congrArg MonadLMod.Hom.hom h)

theorem full_compFunctor : ((rightModule S).compFunctor c).Full where
  map_surjective {f g} h := by
    let u : f ≫ r ⟶ g ≫ r := h.hom
    have hm : ((α_ f r q).hom ≫ f ◁ (rightModule S).actCod) ≫ u =
        u ▷ q ≫ (α_ g r q).hom ≫ g ◁ (rightModule S).actCod := h.comm
    obtain ⟨γ, hγ⟩ := exists_whiskerRight_eq_of_rightAct hs u (by
      rw [rightAct_eq, rightAct_eq, Category.assoc, hm, whisker_exchange_assoc])
    exact ⟨γ, MonadLMod.Hom.ext hγ⟩

/-- **A splitting with split counit is an Eilenberg–Moore object.** -/
theorem isEilenbergMoore_rightModule (hb : ∀ c : B, IsIdempotentComplete (c ⟶ b)) :
    (rightModule S).IsEilenbergMoore := fun c =>
  have := S.faithful_compFunctor hs (c := c)
  have := S.full_compFunctor hs (c := c)
  { essSurj :=
      { mem_essImage N := by
          have hμ : rightAct S.adj.counit l ≫ S.ψ.hom =
              S.ψ.hom ▷ (l ≫ r) ≫ q ◁ S.ψ.hom ≫ monadMul q := by
            rw [← S.mul_ψ, rightAct]
            bicategory
          obtain ⟨f, φ, h⟩ := exists_rightAct_iso S.adj hs (hb c) N.X
            (N.X ◁ S.ψ.hom ≫ N.actCod) (by
              rw [← Bicategory.whiskerLeft_comp_assoc, hμ, comp_whiskerRight, Category.assoc,
                ← whisker_exchange_assoc]
              simp only [Bicategory.whiskerLeft_comp, Category.assoc, N.actCod_assoc]
              simp) (by
              rw [← Bicategory.whiskerLeft_comp_assoc, S.unit_ψ, ← cancel_epi (ρ_ N.X).inv,
                N.actCod_one, Iso.inv_hom_id])
          refine ⟨f, ⟨MonadLMod.isoMk φ ?_⟩⟩
          rw [rightAct_eq, Category.assoc, ← whisker_exchange_assoc, cancel_epi] at h
          exact h } }

end MonadSplitting

end CategoryTheory.Bicategory

end
