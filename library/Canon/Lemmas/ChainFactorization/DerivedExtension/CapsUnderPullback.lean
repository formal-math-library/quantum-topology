/-
Caps of one object in two categories, over a category that maps to both.
-/
import Canon.Lemmas.CategoryTheory.Twisted.DensityFunctor
import Canon.Lemmas.CategoryTheory.Twisted.Pullbacks
import Canon.Lemmas.ChainFactorization.DerivedExtension.Caps

/-!
# Caps over a pullback

Let two dg symmetric monoidal categories `A` and `C` map to a third one, and let a cap be given over
`A` and one over `C`, onto summands that agree in the third.  Then the morphisms into the two capped
objects are joined by quasi-isomorphisms of modules over the pullback of `A` and `C`.

## Main definitions

* `CategoryTheory.DGPullback.change`: modules restricted along the two projections.
* `ChainFactorization.DerivedExtension.Correspond`

## Main results

* `ChainFactorization.DerivedExtension.IsCap.exists_hom_areHomologous`
* `ChainFactorization.DerivedExtension.correspond_of_isCap`: **the caps correspond.**
-/

universe u

noncomputable section

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

namespace ChainFactorization.ContravariantFunctor

variable {R : Type u} [CommRing R] {D : Type u} [Category.{u} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] (P : ContravariantFunctor.{u, u, u, u} R D) {X Y : D} {f : X ⟶ Y}

theorem d_act_of_closed (hf : d X Y f = 0) (x : P.obj Y) :
    P.d X (P.act f x) = P.act f (P.d Y x) := by
  let := P.decomposition Y
  induction x using DirectSum.Decomposition.inductionOn (P.deg Y) with
  | zero => simp
  | homogeneous x => rw [P.d_act f x.2, hf, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem act_bijective (f : X ⟶ Y) [IsIso f] : Function.Bijective (P.act f) :=
  Function.bijective_iff_has_inverse.2 ⟨P.act (inv f),
    fun x => by rw [← P.act_comp, IsIso.inv_hom_id, P.act_id],
    fun x => by rw [← P.act_comp, IsIso.hom_inv_id, P.act_id]⟩

end ChainFactorization.ContravariantFunctor

open ChainFactorization ChainFactorization.DerivedExtension

namespace CategoryTheory.DGPullback

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {C : Type u} [Category.{u} C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
  {D : Type u} [Category.{u} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D] {F : DGSymmetricMonoidalFunctor R A D}
  {G : DGSymmetricMonoidalFunctor R C D} [∀ X Y, IsIso (F.μ X Y)] [∀ X Y, IsIso (G.μ X Y)]
  (P : ContravariantFunctor.{u, u, u, u} R D)

/-- The values of a contravariant functor at the two images of an object of the pullback. -/
def change : ContravariantFunctor.Hom (precomp (sndFunctor F G) (precomp G P))
    (precomp (fstFunctor F G) (precomp F P)) where
  app w := P.act w.hom
  app_mem {w p x} hx := by
    have h := P.act_mem w.hom_mem.1 hx
    rwa [zero_add] at h
  d_app {w} x := (P.d_act_of_closed w.hom_mem.2 x).symm
  app_act {w w'} φ x := by
    refine (P.act_comp w.hom _ x).symm.trans (Eq.trans ?_ (P.act_comp _ w'.hom x))
    exact congrArg (fun f => P.act f x) (DGPullback.w φ).symm

theorem isHomologyIso_change (w : DGPullback F G) :
    IsHomologyIso (P.d (G.obj w.snd)) (P.d (F.obj w.fst)) ((change P).app w) :=
  .of_bijective (LinearMap.ext (change P).d_app) (P.act_bijective w.hom)

end CategoryTheory.DGPullback

namespace ChainFactorization.DerivedExtension

open CategoryTheory.DGPullback GComplex
open StatementNotions.OpenModuli (AreHomologous IsQuasiFullyFaithful homTransformation)

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]

/-- The boundaries of a summand, up to a shift. -/
theorem Summand.mem_range_d {X : ContravariantFunctor.{u, u, u, u} R C} (S : Summand X) {k : ℤ}
    {a : C} {x : S.functor.obj a} : x ∈ LinearMap.range ((shiftFunctor S.functor k).d a) ↔
      x.1 ∈ LinearMap.range (X.d a) := by
  refine ⟨fun ⟨y, hy⟩ => ⟨koszul R k • y.1, hy ▸ map_smul (X.d a) _ _⟩, fun ⟨y, hy⟩ =>
    ⟨koszul R k • ⟨S.proj a y, y, rfl⟩, Subtype.ext ?_⟩⟩
  refine (congrArg (koszul R k • ·) ((map_smul (X.d a) _ _).trans (congrArg (koszul R k • ·)
    ((S.d_proj y).trans (congrArg (S.proj a) hy))))).trans ?_
  rw [smul_smul, koszul_self, one_smul]
  exact S.mem_range.1 x.2

variable [DGSymmetricMonoidalCategory R C] {f : DGSymmetricMonoidalFunctor R A B} {b : B} {k : ℤ}

/-- Composition with a cap as a map of contravariant functors, on morphisms known up to
boundaries. -/
theorem IsCap.exists_hom_areHomologous {g : DGSymmetricMonoidalFunctor R A C} {c : A} {t : C}
    {S : Summand (homFunctor (.id R C) t)} {α : b ⟶ f.obj c} {θ : g.obj c ⟶ t}
    (h : IsCap f g S k α θ) (hf : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _))
    (hθ : closedDegZero C θ) :
    ∃ r : ContravariantFunctor.Hom (homFunctor f b) (precomp g (shiftFunctor S.functor k)),
      (∀ a, IsHomologyIso (d (f.obj a) b) ((shiftFunctor S.functor k).d (g.obj a)) (r.app a)) ∧
      ∀ (a : A) (x : f.obj a ⟶ b) (y : a ⟶ c), AreHomologous (f.map y) (x ≫ α) →
        AreHomologous (g.map y ≫ θ) (r.app a x).1 := by
  obtain ⟨r, hr, hr'⟩ := h.exists_hom hf hθ.1
  refine ⟨r, hr', fun a x y ⟨z, hz⟩ => ?_⟩
  obtain ⟨z, rfl⟩ := (hf a c).2 z
  have hz' : f.map (y - d a c z) = x ≫ α := by
    rw [DGSymmetricMonoidalFunctor.map_sub, f.map_d, hz, sub_sub_cancel]
  refine ⟨g.map z ≫ θ, Eq.trans ?_ (congrArg (g.map y ≫ θ - ·) (hr a x _ hz')).symm⟩
  rw [← Preadditive.sub_comp, DGSymmetricMonoidalFunctor.map_sub, g.map_d, sub_sub_cancel,
    d_comp_of_right _ hθ]

variable {D : Type u} [Category.{u} D] [Preadditive D] [Linear R D] [ChainDGCategory R D]
  [DGSymmetricMonoidalCategory R D] {B' : Type u} [Category.{u} B'] [Preadditive B'] [Linear R B']
  [ChainDGCategory R B'] [DGSymmetricMonoidalCategory R B'] {b' : B'}

/-- The morphisms `α : b ⟶ P v` and `α' : b' ⟶ Q v` **correspond** if the morphisms to `b` and those
to `b'` are joined by quasi-isomorphisms of modules that link `x` and `y` whenever `x ≫ α` and
`y ≫ α'` come from one morphism to `v`. -/
def Correspond (P : DGSymmetricMonoidalFunctor R D B) (Q : DGSymmetricMonoidalFunctor R D B')
    {v : D} (α : b ⟶ P.obj v) (α' : b' ⟶ Q.obj v) : Prop :=
  ∃ (N₁ N₂ N₃ : ContravariantFunctor.{u, u, u, u} R D)
    (r₁ : ContravariantFunctor.Hom (homFunctor P b) N₁) (r₂ : ContravariantFunctor.Hom N₂ N₁)
    (r₃ : ContravariantFunctor.Hom N₂ N₃) (r₄ : ContravariantFunctor.Hom (homFunctor Q b') N₃),
    (∀ w, IsHomologyIso (d (P.obj w) b) (N₁.d w) (r₁.app w)) ∧
    (∀ w, IsHomologyIso (N₂.d w) (N₁.d w) (r₂.app w)) ∧
    (∀ w, IsHomologyIso (N₂.d w) (N₃.d w) (r₃.app w)) ∧
    (∀ w, IsHomologyIso (d (Q.obj w) b') (N₃.d w) (r₄.app w)) ∧
    ∀ (w : D) (x : P.obj w ⟶ b) (y : Q.obj w ⟶ b') (e : w ⟶ v),
      d _ _ x = 0 → d _ _ y = 0 → d _ _ e = 0 →
      AreHomologous (P.map e) (x ≫ α) → AreHomologous (Q.map e) (y ≫ α') →
      ∃ z, N₂.d w z = 0 ∧ r₂.app w z - r₁.app w x ∈ LinearMap.range (N₁.d w) ∧
        r₃.app w z - r₄.app w y ∈ LinearMap.range (N₃.d w)

variable {A' : Type u} [Category.{u} A'] [Preadditive A'] [Linear R A'] [ChainDGCategory R A']
  [DGSymmetricMonoidalCategory R A'] {M : Type u} [Category.{u} M] [Preadditive M] [Linear R M]
  [ChainDGCategory R M] [DGSymmetricMonoidalCategory R M] {F : DGSymmetricMonoidalFunctor R A D}
  {G : DGSymmetricMonoidalFunctor R C D} [∀ X Y, IsIso (F.μ X Y)] [∀ X Y, IsIso (G.μ X Y)]
  {H : DGSymmetricMonoidalFunctor R C A'} {g : DGSymmetricMonoidalFunctor R A' M}
  {i : DGSymmetricMonoidalFunctor R A' B'}

/-- **Caps over a pullback.** A cap over `A` and a cap over `C` correspond, as morphisms over the
pullback of `A` and `C`, if their summands are images of one summand over `C`. -/
theorem correspond_of_isCap {v : DGPullback F G}
    (hf : ∀ a a' : A, Function.Bijective (f.map : (a ⟶ a') → _))
    (hi : ∀ a a' : A', Function.Bijective (i.map : (a ⟶ a') → _))
    {S : Summand (homFunctor (.id R C) v.snd)} {S₁ : Summand (homFunctor (.id R D) (G.obj v.snd))}
    {S₂ : Summand (homFunctor (.id R M) (g.obj (H.obj v.snd)))}
    (h₁ : ∀ a (x : a ⟶ v.snd), G.map (S.proj a x) = S₁.proj (G.obj a) (G.map x))
    (h₂ : ∀ a (x : a ⟶ v.snd), g.map (H.map (S.proj a x)) =
      S₂.proj (g.obj (H.obj a)) (g.map (H.map x)))
    (hG : IsQuasiFullyFaithful G) (hH : IsQuasiFullyFaithful (H.comp g)) {α : b ⟶ f.obj v.fst}
    (hα : IsCap f F S₁ k α v.hom) {α' : b' ⟶ i.obj (H.obj v.snd)} (hα' : IsCap i g S₂ k α' (𝟙 _)) :
    Correspond ((fstFunctor F G).comp f) (((sndFunctor F G).comp H).comp i) (v := v) α α' := by
  obtain ⟨r, hr, hr'⟩ := hα.exists_hom_areHomologous hf v.hom_mem
  obtain ⟨s, hs, hs'⟩ := hα'.exists_hom_areHomologous hi ((closedDegZero M).id_mem _)
  let t₁ := Summand.map (f := G) S S₁ (homTransformation G v.snd) h₁
  let t₂ := Summand.map (f := H.comp g) S S₂ (homTransformation (H.comp g) v.snd) h₂
  have ht₁ (a : C) : IsHomologyIso ((shiftFunctor S.functor k).d a)
      ((shiftFunctor S₁.functor k).d (G.obj a)) (t₁.app a) :=
    isHomologyIso_smul (Summand.isHomologyIso_map (f := G) (r := homTransformation G v.snd)
      S S₁ h₁ (hG a v.snd)) k
  have ht₂ (a : C) : IsHomologyIso ((shiftFunctor S.functor k).d a)
      ((shiftFunctor S₂.functor k).d (g.obj (H.obj a))) (t₂.app a) :=
    isHomologyIso_smul (Summand.isHomologyIso_map (f := H.comp g)
      (r := homTransformation (H.comp g) v.snd) S S₂ h₂ (hH a v.snd)) k
  let t := shiftOver t₁ k
  let c := change (F := F) (G := G) (shiftFunctor S₁.functor k)
  let r₂ : ContravariantFunctor.Hom (precomp (sndFunctor F G) (shiftFunctor S.functor k))
      (precomp (fstFunctor F G) (precomp F (shiftFunctor S₁.functor k))) :=
    { app w := c.app w ∘ₗ t.app w.snd
      app_mem h := c.app_mem (t.app_mem h)
      d_app {w} x := (congrArg (c.app w) (t.d_app x)).trans (c.d_app _)
      app_act {w _} φ x := (congrArg (c.app w) (t.app_act _ x)).trans (c.app_act φ _) }
  have hr₂ (w : DGPullback F G) : IsHomologyIso ((shiftFunctor S.functor k).d w.snd)
      ((shiftFunctor S₁.functor k).d (F.obj w.fst)) (r₂.app w) :=
    (ht₁ w.snd).comp (isHomologyIso_change _ w)
  refine ⟨precomp (fstFunctor F G) (precomp F (shiftFunctor S₁.functor k)),
    precomp (sndFunctor F G) (shiftFunctor S.functor k),
    precomp ((sndFunctor F G).comp (H.comp g)) (shiftFunctor S₂.functor k),
    ⟨fun w => r.app w.fst, fun h => r.app_mem h, fun x => r.d_app x, fun φ x => r.app_act _ x⟩,
    r₂, precompHom _ (shiftOver t₂ k),
    ⟨fun w => s.app (H.obj w.snd), fun h => s.app_mem h, fun x => s.d_app x,
      fun φ x => s.app_act _ x⟩,
    fun w => hr w.fst, hr₂, fun w => ht₂ w.snd, fun w => hs (H.obj w.snd),
    fun w x y e hx hy he hex hey => ?_⟩
  obtain ⟨z, hz, hz'⟩ := (hr₂ w).2.2 (r.app w.fst x)
    ((r.d_app x).symm.trans ((congrArg _ hx).trans (map_zero _)))
  refine ⟨z, hz, neg_sub (r.app w.fst x) (r₂.app w z) ▸ neg_mem hz', S₂.mem_range_d.2 ?_⟩
  -- the morphism `z` lifts `x ≫ α`, hence is homologous to the part of `e` in `C`
  let z' : w.snd ⟶ v.snd := z.1
  have h₃ : AreHomologous (w.hom ≫ G.map (right w v e)) (w.hom ≫ G.map z') :=
    DGPullback.w e ▸ (hr' w.fst x _ hex).trans (S₁.mem_range_d.1 hz')
  have h₄ : AreHomologous z' (right w v e) := by
    have h₀ : koszul R k • d _ _ z' = 0 := congrArg Subtype.val hz
    refine (hG w.snd v.snd).2.1 _ ?_ ?_
    · rw [map_sub, show d _ _ (right w v e) = 0 from congrArg (right w v) he, sub_zero,
        ← one_smul R (d _ _ z'), ← koszul_self k, ← smul_smul, h₀, smul_zero]
    · rw [map_sub]
      have h := h₃.symm.comp_left (closedDegZero_inv _ w.hom_mem).2
      rwa [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at h
  have h₅ := hs' (H.obj w.snd) y _ hey
  rw [Category.comp_id] at h₅
  exact (DGSymmetricMonoidalFunctor.areHomologous_map (F := H.comp g) h₄).trans h₅

end ChainFactorization.DerivedExtension
