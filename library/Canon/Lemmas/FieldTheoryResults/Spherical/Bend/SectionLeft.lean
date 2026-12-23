/-
A relative Deligne tensor product recognised on generators by a section of the first variable.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsSection

/-!
# Recognition by a section of the first variable

The recognition of relative Deligne tensor products on generators with the roles of the two
variables exchanged: the section varies the first variable at a fixed object of the second.

* `FieldTheoryResults.Spherical.isRelativeDeligneProduct_of_section_fst`: the criterion.
* `FieldTheoryResults.Spherical.exists_isRelativeDeligneProduct_fst`: the recognition on generators.
-/

namespace FieldTheoryResults.Spherical

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- A balanced functor `F` is universal when `l ↦ F (S l, n₀)` is the identity and `F` followed
by `l ↦ τ (S l, n₀)` is a universal `τ`. -/
theorem isRelativeDeligneProduct_of_section_fst
    {W : Type u} [Category.{v} W] [MonoidalCategory W]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
    {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
    {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
    {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
    {τ : BalancedFunctor k W M N R} (hτ : IsRelativeDeligneProduct k τ)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : BalancedFunctor k W M N L)
    (n₀ : N) (S : L ⥤ M) (hS : IsRightExactLinear k (S ⋙ τ.functor.flip.obj n₀))
    (e₁ : S ⋙ F.functor.flip.obj n₀ ≅ 𝟭 L)
    (e₂ : F.postcomp (S ⋙ τ.functor.flip.obj n₀) hS ≅ τ) : IsRelativeDeligneProduct k F := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  obtain ⟨aR, haR⟩ := hτ.abelian
  subst haR
  have := hτ.isEquivalence L
  have := hτ.isEquivalence R
  let Fbar := (τ.postcompFunctor L).objPreimage F
  let φ : τ.postcomp Fbar.obj Fbar.property ≅ F := (τ.postcompFunctor L).objObjPreimageIso F
  let G : L ⥤ R := S ⋙ τ.functor.flip.obj n₀
  let X : (rightExactLinear k R R).FullSubcategory := ⟨Fbar.obj ⋙ G, Fbar.property.comp hS⟩
  let Y : (rightExactLinear k R R).FullSubcategory := ⟨𝟭 R, isRightExactLinear_id⟩
  let ψ : (τ.postcompFunctor R).obj X ≅ (τ.postcompFunctor R).obj Y :=
    BalancedFunctor.isoMk (Iso.refl _) (fun m c n => by
      change G.map (Fbar.obj.map (τ.balancing m c n).hom) ≫ 𝟙 _ =
        𝟙 _ ≫ G.map (Fbar.obj.map (τ.balancing m c n).hom)
      rw [Category.comp_id, Category.id_comp]) ≪≫
    BalancedFunctor.postcompIso φ G hS ≪≫ e₂ ≪≫
    BalancedFunctor.isoMk (Iso.refl _) (fun m c n => by
      change (τ.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (τ.balancing m c n).hom
      rw [Category.comp_id, Category.id_comp])
  let η : Fbar.obj ⋙ G ≅ 𝟭 R :=
    (rightExactLinear k R R).ι.mapIso ((τ.postcompFunctor R).preimageIso ψ)
  let ε : G ⋙ Fbar.obj ≅ 𝟭 L :=
    Functor.associator S (τ.functor.flip.obj n₀) Fbar.obj ≪≫
      Functor.isoWhiskerLeft S
        (((flipFunctor _ _ _).mapIso (BalancedFunctor.functorIso φ)).app n₀) ≪≫ e₁
  have hFbar : Fbar.obj.IsEquivalence :=
    (CategoryTheory.Equivalence.mk Fbar.obj G η.symm ε).isEquivalence_functor
  exact (hτ.postcomp_of_isEquivalence Fbar.obj Fbar.property).of_iso φ

variable
  {X : Type (v + 1)} [Category.{v} X] [MonoidalCategory X]
  {W : Type (v + 1)} [Category.{v} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (v + 1)} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type (v + 1)} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A relative Deligne tensor product recognised on generators, by a section of the first
variable at the object `y₀` of the second. -/
theorem exists_isRelativeDeligneProduct_fst [IsFiniteAbelian k W]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] (hW : Nonempty (RigidCategory W))
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Ξ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F)
    (e₀ : V ⋙ F ⋙ (Functor.whiskeringLeft Y' N L).obj V' ≅ Ξ.functor) (y₀ : Y') (S : L ⥤ Y)
    (hS : IsRightExactLinear k (S ⋙ V)) (e₁ : S ⋙ Ξ.functor.flip.obj y₀ ≅ 𝟭 L)
    (hΞ : ∀ (R : Type (v + 1)) [Category.{v} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.flip.obj y₀)))) :
    ∃ B : BalancedFunctor k W M N L,
      IsRelativeDeligneProduct k B ∧ Nonempty ((B.restrictData r l).Iso Ξ) := by
  obtain ⟨B, hB, ⟨eB⟩⟩ := BalancedData.exists_balancedFunctor_functor_eq hL hM hN hU hV hV' r l
    Ξ F hF (fun y y' => (e₀.app y).app y')
    (fun g y' => congrArg (fun t => t.app y') (e₀.hom.naturality g))
    (fun y _ _ g => (e₀.hom.app y).naturality g)
  subst hB
  obtain ⟨R, _, _, _, τ, -, hτ, -⟩ :=
    TensorCat.exists_isRelativeDeligneProduct.{w, v, v + 1} hW hM hN
  have hG : IsRightExactLinear k ((S ⋙ V) ⋙ τ.functor.flip.obj (V'.obj y₀)) :=
    hS.comp (τ.isRightExactBilinear.2 _)
  obtain ⟨eτ⟩ := hΞ R (τ.restrictData r l)
  have eΓ : ((B.postcomp _ hG).restrictData r l).Iso (τ.restrictData r l) :=
    ((B.restrictDataPostcompIso r l _ hG).trans (eB.postcomp _)).trans eτ.symm
  obtain ⟨e₂, -⟩ := BalancedFunctor.exists_iso_of_restrictData hτ.abelian hM hU hV hV' r l _ _ eΓ
  exact ⟨B, isRelativeDeligneProduct_of_section_fst hτ hL B (V'.obj y₀) (S ⋙ V) hG
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S
      (((flipFunctor _ _ _).mapIso e₀).app y₀) ≪≫ e₁) e₂, ⟨eB⟩⟩

end FieldTheoryResults.Spherical
