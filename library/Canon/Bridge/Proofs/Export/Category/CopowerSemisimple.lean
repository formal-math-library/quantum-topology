import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SemisimpleField

/-!
# Deligne–Kelly products of finite semisimple categories over perfect fields

Over a perfect field of any characteristic a Deligne–Kelly product of ind-completions of finite
semisimple categories is again one. Over vector spaces a section of the evaluations that is natural
is already linear, so no averaging, and hence no hypothesis on the characteristic, is needed.
-/

open CategoryTheory Limits MonoidalCategory Canon
open scoped MonoidalLeftAction

namespace Export.CopowerSemisimple

universe v u

attribute [local instance] Canon.Copower.leftAction Canon.Copower.rightAction

variable {k : Type v} [Field k]

section

variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [HasCoproducts.{v} N]

omit [Preadditive N] [Linear k N] [HasCoproducts.{v} N] in
/-- A point of a vector space as a morphism out of the unit sends one to that point. -/
theorem toSpanSingleton_one {c : ModuleCat.{v} k} (x : c) :
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k c x) : 𝟙_ (ModuleCat.{v} k) ⟶ c).hom (1 : k) =
      x := by
  exact one_smul k x

/-- The coprojection of a copower at a vector is the action of that vector on the unit. -/
theorem ι_eq_act {c : ModuleCat.{v} k} (n : N) (x : c) :
    Copower.ι c n x = (λₗ n).inv ≫
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k c x) : 𝟙_ (ModuleCat.{v} k) ⟶ c) ⊵ₗ n := by
  change Copower.ι c n x = Copower.ι (𝟙_ (ModuleCat.{v} k)) n (1 : k) ≫ Copower.mapLeft _ n
  rw [Copower.ι_mapLeft, toSpanSingleton_one]

/-- Two morphisms out of an action of a vector space agree if they agree after every point. -/
theorem act_hom_ext {c : ModuleCat.{v} k} {n Y : N} {f f' : c ⊙ₗ n ⟶ Y}
    (h : ∀ x : 𝟙_ (ModuleCat.{v} k) ⟶ c, x ⊵ₗ n ≫ f = x ⊵ₗ n ≫ f') : f = f' :=
  Copower.hom_ext fun x => by
    rw [ι_eq_act, Category.assoc, Category.assoc, h]

variable {g : N} {U : N ⥤ ModuleCat.{v} k}
  (adj : MonoidalLeftAction.actionRight (ModuleCat.{v} k) g ⊣ U)

/-- Over vector spaces natural sections of the evaluations at compact objects are linear. -/
theorem section_linear (δ : ∀ n : N, IsFinitelyPresentable.{v} n → (n ⟶ U.obj n ⊙ₗ g))
    (hnat : ∀ (n n' : N) (hn : IsFinitelyPresentable.{v} n) (hn' : IsFinitelyPresentable.{v} n')
      (u : n ⟶ n'), u ≫ δ n' hn' = δ n hn ≫ U.map u ⊵ₗ g)
    (c : ModuleCat.{v} k) (n : N) (hn : IsFinitelyPresentable.{v} n)
    (hcn : IsFinitelyPresentable.{v} (c ⊙ₗ n)) :
    δ (c ⊙ₗ n) hcn =
      c ⊴ₗ δ n hn ≫ (αₗ c (U.obj n) g).inv ≫ InternalEnd.tau adj c n ⊵ₗ g := by
  refine act_hom_ext fun x => ?_
  let w : 𝟙_ (ModuleCat.{v} k) ⊙ₗ n ⟶ U.obj (c ⊙ₗ n) ⊙ₗ g :=
    (λₗ n).hom ≫ δ n hn ≫ U.map ((λₗ n).inv ≫ x ⊵ₗ n) ⊵ₗ g
  have hl : x ⊵ₗ n ≫ δ (c ⊙ₗ n) hcn = w := by
    have h := hnat n (c ⊙ₗ n) hn hcn ((λₗ n).inv ≫ x ⊵ₗ n)
    rw [Category.assoc] at h
    exact (Iso.inv_comp_eq _).1 h
  have ht : x ▷ U.obj n ≫ InternalEnd.tau adj c n =
      (λ_ (U.obj n)).hom ≫ U.map ((λₗ n).inv ≫ x ⊵ₗ n) := by
    rw [InternalEnd.tau_naturality_left, ← InternalEnd.tau_unit adj n, Category.assoc,
      ← U.map_comp, Iso.hom_inv_id_assoc]
  rw [hl, ← MonoidalLeftAction.action_exchange_assoc]
  have hα : x ⊵ₗ (U.obj n ⊙ₗ g) ≫ (αₗ c (U.obj n) g).inv =
      (αₗ (𝟙_ (ModuleCat.{v} k)) (U.obj n) g).inv ≫ (x ▷ U.obj n) ⊵ₗ g := by
    simp
  rw [reassoc_of% hα, ← MonoidalLeftAction.comp_actionHomLeft, ht,
    MonoidalLeftAction.comp_actionHomLeft]
  have hlam : (αₗ (𝟙_ (ModuleCat.{v} k)) (U.obj n) g).inv ≫ (λ_ (U.obj n)).hom ⊵ₗ g =
      (λₗ (U.obj n ⊙ₗ g)).hom := by
    simp
  rw [reassoc_of% hlam, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]

end

variable [PerfectField k] {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
  [IsIndFiniteSemisimple k N] [HasCoproducts.{v} N]

/-- Over a perfect field the internal endomorphism algebra of a compact generator with split
evaluations has a section of its multiplication that is a map of bimodules. -/
theorem exists_bimodule_section {g : N} {U : N ⥤ ModuleCat.{v} k}
    (adj : MonoidalLeftAction.actionRight (ModuleCat.{v} k) g ⊣ U) (hU : Canon.IsCocontinuousLinear k U)
    (hUc : IsCompactPreserving U) [hg : IsFinitelyPresentable.{v} g]
    [∀ c n, IsIso (InternalEnd.tau adj c n)]
    (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ InternalEnd.ev adj n = 𝟙 n) :
    ∃ s : U.obj g ⟶ U.obj g ⊗ U.obj g,
      InternalEnd.act adj g ≫ s =
        U.obj g ◁ s ≫ (α_ _ _ _).inv ≫ InternalEnd.act adj g ▷ U.obj g ∧
      InternalEnd.act adj g ≫ s =
        s ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ InternalEnd.act adj g ∧
      s ≫ InternalEnd.act adj g = 𝟙 _ := by
  obtain ⟨σ, hev, hnat⟩ :=
    InternalEnd.exists_natural_section (A := ModuleCat.{v} k) Copower.isCocontinuousLinear_mapLeft
      adj hU hsplit
  have hUg : IsFinitelyPresentable.{v} (U.obj g) := hUc g hg
  have hUgg := isFinitelyPresentable_actionObj (k := k)
    (fun V : ModuleCat.{v} k => (Copower.isCocontinuousLinear_mapRight (k := k) (M := N) (V := V)))
    (U.obj g) g
  refine ⟨InternalEnd.comulOfSection adj (σ g hg), InternalEnd.act_comulOfSection_left adj ?_,
    InternalEnd.act_comulOfSection_right adj, InternalEnd.comulOfSection_act adj (hev g hg)⟩
  rw [hnat _ _ hUgg hg (InternalEnd.ev adj g), section_linear adj σ hnat (U.obj g) g hg hUgg]
  simp [InternalEnd.act]

variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [IsIndFiniteSemisimple k M]

/-- Over a perfect field a Deligne–Kelly product of ind-completions of finite semisimple
categories is abelian and is again one. -/
theorem exists_isIndFiniteSemisimple {P : Type (max u v)} [Category.{v} P] [Preadditive P]
    [Linear k P] {F : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k F) :
    ∃ a : IsAbelianCategory P, letI := a.abelian; IsIndFiniteSemisimple k P := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have hMr := fun V : ModuleCat.{v} k =>
    Copower.isCocontinuousLinear_mapRight (k := k) (M := M) (V := V)
  have hMl := fun m : M => Copower.isCocontinuousLinear_mapLeft (k := k) m
  have hNr := fun n : N => Copower.isCocontinuousLinear_mapLeft (k := k) n
  have hNl := fun V : ModuleCat.{v} k =>
    Copower.isCocontinuousLinear_mapRight (k := k) (M := N) (V := V)
  obtain ⟨g, U, adj, ⟨hg, hUc⟩, hU, _, hsplit⟩ := exists_splitGenerator (A := ModuleCat.{v} k) hNr hNl
  obtain ⟨s, hl, hr, hs⟩ := exists_bimodule_section adj hU hUc hsplit
  have := IsIndFiniteSemisimple.isLocallyPresentable k (M := M)
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).additive
  have := (InternalEnd.monad_isCocontinuousLinear adj M hMr).linear
  have := hUc g hg
  let _ := InternalEnd.algebraLinear k (InternalEnd.monad adj M)
  obtain ⟨ha, hP⟩ := InternalEnd.exists_isIndFiniteSemisimple_algebra hMr adj hl hr hs
  let _ := ha.abelian
  obtain ⟨e, he, -⟩ :=
    (InternalEnd.isBalancedDeligneKellyProduct adj hMr hMl hU hsplit).exists_equivalence
      (Copower.isBalancedDeligneKellyProduct h)
  have := he.additive
  have := he.linear
  refine ⟨.of_equivalence e, ?_⟩
  let _ := (IsAbelianCategory.of_equivalence e).abelian
  exact .of_equivalence e

end Export.CopowerSemisimple
