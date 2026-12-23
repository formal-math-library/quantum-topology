import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Monoidal.UnitCompatible

/-!
# Balanced functors along isomorphic actions

Let two monoidal functors into the acting categories of a right and of a left module category be
replaced by monoidally isomorphic ones. A balanced functor for the first pair becomes one for the
second by moving the balancing along the two isomorphisms, and a balanced Deligne–Kelly product
stays one.

* `BraidedDualizability.RestrictedBalanced`, `BraidedDualizability.RestrictedCocontinuous`: the
  balanced functors for restricted actions, with their laws in terms of the actions restricted.
* `BraidedDualizability.changeAction`, `BraidedDualizability.changeActionFunctor`: the change of
  actions.
* `BraidedDualizability.isEquivalence_changeActionFunctor`: it is an equivalence.
* `BraidedDualizability.isBalancedDeligneKellyProduct_changeAction`: products are preserved.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability

universe w v u u₁ u₂ u₃ u₄ u₅

variable (k : Type w) [CommRing k]
  {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₃} [Category.{v} D] [MonoidalCategory D]
  (F : A ⥤ C) [F.Monoidal] (G : A ⥤ D) [G.Monoidal]
  (M : Type u₄) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u₅) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balanced functors out of `M` and `N` for the actions of `A` through `F` and `G`. -/
abbrev RestrictedBalanced : Type _ :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  Canon.BalancedFunctor k A M N L

variable {k F G M N L}

namespace RestrictedBalanced

variable (B : RestrictedBalanced k F G M N L)

/-- The bifunctor of a balanced functor for restricted actions. -/
abbrev bifunctor : M ⥤ N ⥤ L :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.toFunctor

/-- The balancing, written with the actions that are restricted. -/
abbrev shift (m : M) (a : A) (n : N) :
    (B.bifunctor.obj (m ⊙ᵣ F.obj a)).obj n ≅ (B.bifunctor.obj m).obj (G.obj a ⊙ₗ n) :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.balance m a n

/-- The balancing is natural in the object of the first module category. -/
theorem shift_naturality_left {m m' : M} (f : m ⟶ m') (a : A) (n : N) :
    (B.bifunctor.map (f ⊵ᵣ F.obj a)).app n ≫ (B.shift m' a n).hom =
      (B.shift m a n).hom ≫ (B.bifunctor.map f).app (G.obj a ⊙ₗ n) :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.balance_naturality_left f a n

/-- The balancing is natural in the acting object. -/
theorem shift_naturality_middle (m : M) {a a' : A} (g : a ⟶ a') (n : N) :
    (B.bifunctor.map (m ⊴ᵣ F.map g)).app n ≫ (B.shift m a' n).hom =
      (B.shift m a n).hom ≫ (B.bifunctor.obj m).map (G.map g ⊵ₗ n) :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.balance_naturality_middle m g n

/-- The balancing is natural in the object of the second module category. -/
theorem shift_naturality_right (m : M) (a : A) {n n' : N} (h : n ⟶ n') :
    (B.bifunctor.obj (m ⊙ᵣ F.obj a)).map h ≫ (B.shift m a n').hom =
      (B.shift m a n).hom ≫ (B.bifunctor.obj m).map (G.obj a ⊴ₗ h) :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.balance_naturality_right m a h

/-- The pentagon identity of the balancing. -/
theorem shift_pentagon (m : M) (a a' : A) (n : N) :
    (B.shift m (a ⊗ a') n).hom ≫
        (B.bifunctor.obj m).map (δ G a a' ⊵ₗ n ≫
          (MonoidalLeftAction.actionAssocIso (G.obj a) (G.obj a') n).hom) =
      (B.bifunctor.map (m ⊴ᵣ δ F a a' ≫
          (MonoidalRightAction.actionAssocIso m (F.obj a) (F.obj a')).hom)).app n ≫
        (B.shift (m ⊙ᵣ F.obj a) a' n).hom ≫ (B.shift m a (G.obj a' ⊙ₗ n)).hom :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.pentagon m a a' n

/-- The triangle identity of the balancing. -/
theorem shift_triangle (m : M) (n : N) :
    (B.shift m (𝟙_ A) n).hom ≫
        (B.bifunctor.obj m).map (η G ⊵ₗ n ≫ (MonoidalLeftAction.actionUnitIso n).hom) =
      (B.bifunctor.map (m ⊴ᵣ η F ≫ (MonoidalRightAction.actionUnitIso m).hom)).app n :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.triangle m n

end RestrictedBalanced

variable {F' : A ⥤ C} [F'.Monoidal] {G' : A ⥤ D} [G'.Monoidal]
  (θ : F ≅ F') [NatTrans.IsMonoidal θ.hom] (θ' : G ≅ G') [NatTrans.IsMonoidal θ'.hom]

/-- A balanced functor for the actions through `F` and `G` as one for the actions through `F'`
and `G'`: the balancing is moved along the two isomorphisms. -/
@[reducible]
noncomputable def changeAction (B : RestrictedBalanced k F G M N L) :
    RestrictedBalanced k F' G' M N L :=
  letI := Canon.restrictRightAction F' M
  letI := Canon.restrictLeftAction G' N
  { toFunctor := B.bifunctor
    rightExactLinear_left :=
      letI := Canon.restrictRightAction F M
      letI := Canon.restrictLeftAction G N
      B.rightExactLinear_left
    rightExactLinear_right :=
      letI := Canon.restrictRightAction F M
      letI := Canon.restrictLeftAction G N
      B.rightExactLinear_right
    balance := fun m a n =>
      (B.bifunctor.mapIso
          ((MonoidalRightAction.actionLeft C m).mapIso (θ.app a).symm)).app n ≪≫
        B.shift m a n ≪≫
          (B.bifunctor.obj m).mapIso ((MonoidalLeftAction.actionRight D n).mapIso (θ'.app a))
    balance_naturality_left := fun {m m'} f a n => by
      change (B.bifunctor.map (f ⊵ᵣ F'.obj a)).app n ≫
          ((B.bifunctor.map (m' ⊴ᵣ θ.inv.app a)).app n ≫ (B.shift m' a n).hom ≫
            (B.bifunctor.obj m').map (θ'.hom.app a ⊵ₗ n)) =
        ((B.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫ (B.shift m a n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)) ≫
          (B.bifunctor.map f).app (G'.obj a ⊙ₗ n)
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← MonoidalRightAction.action_exchange,
        Functor.map_comp, NatTrans.comp_app_assoc, reassoc_of% (B.shift_naturality_left f a n)]
      simp
    balance_naturality_middle := fun m {a a'} g n => by
      change (B.bifunctor.map (m ⊴ᵣ F'.map g)).app n ≫
          ((B.bifunctor.map (m ⊴ᵣ θ.inv.app a')).app n ≫ (B.shift m a' n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app a' ⊵ₗ n)) =
        ((B.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫ (B.shift m a n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)) ≫
          (B.bifunctor.obj m).map (G'.map g ⊵ₗ n)
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← MonoidalRightAction.actionHomRight_comp,
        θ.inv.naturality, MonoidalRightAction.actionHomRight_comp,
        Functor.map_comp, NatTrans.comp_app_assoc, reassoc_of% (B.shift_naturality_middle m g n)]
      simp only [Category.assoc, ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft,
        θ'.hom.naturality]
    balance_naturality_right := fun m a {n n'} h => by
      change (B.bifunctor.obj (m ⊙ᵣ F'.obj a)).map h ≫
          ((B.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n' ≫ (B.shift m a n').hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n')) =
        ((B.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫ (B.shift m a n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)) ≫
          (B.bifunctor.obj m).map (G'.obj a ⊴ₗ h)
      rw [NatTrans.naturality_assoc, reassoc_of% (B.shift_naturality_right m a h)]
      simp only [Category.assoc, ← Functor.map_comp, MonoidalLeftAction.action_exchange]
    pentagon := fun m a a' n => by
      change ((B.bifunctor.map (m ⊴ᵣ θ.inv.app (a ⊗ a'))).app n ≫ (B.shift m (a ⊗ a') n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app (a ⊗ a') ⊵ₗ n)) ≫
          (B.bifunctor.obj m).map (δ G' a a' ⊵ₗ n ≫
            (MonoidalLeftAction.actionAssocIso (G'.obj a) (G'.obj a') n).hom) =
        (B.bifunctor.map (m ⊴ᵣ δ F' a a' ≫
            (MonoidalRightAction.actionAssocIso m (F'.obj a) (F'.obj a')).hom)).app n ≫
          ((B.bifunctor.map ((m ⊙ᵣ F'.obj a) ⊴ᵣ θ.inv.app a')).app n ≫
              (B.shift (m ⊙ᵣ F'.obj a) a' n).hom ≫
                (B.bifunctor.obj (m ⊙ᵣ F'.obj a)).map (θ'.hom.app a' ⊵ₗ n)) ≫
            (B.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app (G'.obj a' ⊙ₗ n) ≫
              (B.shift m a (G'.obj a' ⊙ₗ n)).hom ≫
                (B.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ (G'.obj a' ⊙ₗ n))
      have hl : θ'.hom.app (a ⊗ a') ⊵ₗ n ≫ δ G' a a' ⊵ₗ n ≫
            (MonoidalLeftAction.actionAssocIso (G'.obj a) (G'.obj a') n).hom =
          (δ G a a' ⊵ₗ n ≫ (MonoidalLeftAction.actionAssocIso (G.obj a) (G.obj a') n).hom) ≫
            G.obj a ⊴ₗ (θ'.hom.app a' ⊵ₗ n) ≫ θ'.hom.app a ⊵ₗ (G'.obj a' ⊙ₗ n) := by
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← Canon.natTrans_isMonoidal_δ,
          MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc,
          ← MonoidalLeftAction.actionHom_id (θ'.hom.app a ⊗ₘ θ'.hom.app a') n,
          MonoidalLeftAction.actionAssocIso_hom_naturality,
          MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_def']
      have hr : m ⊴ᵣ θ.inv.app (a ⊗ a') ≫ m ⊴ᵣ δ F a a' ≫
            (MonoidalRightAction.actionAssocIso m (F.obj a) (F.obj a')).hom =
          (m ⊴ᵣ δ F' a a' ≫
              (MonoidalRightAction.actionAssocIso m (F'.obj a) (F'.obj a')).hom) ≫
            (m ⊙ᵣ F'.obj a) ⊴ᵣ θ.inv.app a' ≫ (m ⊴ᵣ θ.inv.app a) ⊵ᵣ F.obj a' := by
        rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← Canon.natTrans_isMonoidal_δ,
          MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc,
          ← MonoidalRightAction.id_actionHom m (θ.inv.app a ⊗ₘ θ.inv.app a'),
          MonoidalRightAction.actionAssocIso_hom_naturality,
          MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_def']
      simp only [Category.assoc, ← Functor.map_comp]
      rw [hl, Functor.map_comp, reassoc_of% (B.shift_pentagon m a a' n)]
      simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, hr]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]
      rw [← reassoc_of% (B.shift_naturality_right m a (θ'.hom.app a' ⊵ₗ n)),
        reassoc_of% (B.shift_naturality_left (m ⊴ᵣ θ.inv.app a) a' n)]
    triangle := fun m n => by
      change ((B.bifunctor.map (m ⊴ᵣ θ.inv.app (𝟙_ A))).app n ≫ (B.shift m (𝟙_ A) n).hom ≫
            (B.bifunctor.obj m).map (θ'.hom.app (𝟙_ A) ⊵ₗ n)) ≫
          (B.bifunctor.obj m).map (η G' ⊵ₗ n ≫ (MonoidalLeftAction.actionUnitIso n).hom) =
        (B.bifunctor.map (m ⊴ᵣ η F' ≫ (MonoidalRightAction.actionUnitIso m).hom)).app n
      simp only [Category.assoc, ← Functor.map_comp,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Canon.natTrans_isMonoidal_η,
        B.shift_triangle]
      rw [← NatTrans.comp_app, ← Functor.map_comp, ← MonoidalRightAction.actionHomRight_comp_assoc,
        Canon.natTrans_isMonoidal_η] }

variable (k F G M N L) in
/-- The balanced functors for restricted actions that are cocontinuous in each variable. -/
abbrev RestrictedCocontinuous : Type _ :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  Canon.CocontinuousBalancedFunctor k A M N L

namespace RestrictedCocontinuous

variable (B : RestrictedCocontinuous k F G M N L) {B' : RestrictedCocontinuous k F G M N L}

/-- The underlying balanced functor. -/
abbrev toRestricted : RestrictedBalanced k F G M N L :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  B.obj

variable {B}

/-- The natural transformation underlying a morphism. -/
abbrev natTrans (t : B ⟶ B') : B.toRestricted.bifunctor ⟶ B'.toRestricted.bifunctor :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  t.hom.toNatTrans

/-- Morphisms commute with the balancings. -/
theorem natTrans_comm (t : B ⟶ B') (m : M) (a : A) (n : N) :
    (B.toRestricted.shift m a n).hom ≫ ((natTrans t).app m).app (G.obj a ⊙ₗ n) =
      ((natTrans t).app (m ⊙ᵣ F.obj a)).app n ≫ (B'.toRestricted.shift m a n).hom :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  t.hom.comm m a n

/-- A natural transformation commuting with the balancings gives a morphism. -/
def homMk (τ : B.toRestricted.bifunctor ⟶ B'.toRestricted.bifunctor)
    (h : ∀ (m : M) (a : A) (n : N),
      (B.toRestricted.shift m a n).hom ≫ (τ.app m).app (G.obj a ⊙ₗ n) =
        (τ.app (m ⊙ᵣ F.obj a)).app n ≫ (B'.toRestricted.shift m a n).hom) : B ⟶ B' :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  ObjectProperty.homMk { toNatTrans := τ, comm := h }

/-- Morphisms with one underlying natural transformation are equal. -/
theorem hom_ext {t t' : B ⟶ B'} (h : natTrans t = natTrans t') : t = t' :=
  letI := Canon.restrictRightAction F M
  letI := Canon.restrictLeftAction G N
  ObjectProperty.hom_ext _ (Canon.BalancedFunctor.hom_ext h)

end RestrictedCocontinuous

/-- The change of actions on balanced functors cocontinuous in each variable. -/
noncomputable def changeActionFunctor :
    RestrictedCocontinuous k F G M N L ⥤ RestrictedCocontinuous k F' G' M N L where
  obj B := ⟨changeAction θ θ' B.toRestricted, B.property⟩
  map {B B'} t := RestrictedCocontinuous.homMk
      (RestrictedCocontinuous.natTrans (B := B) (B' := B') t) fun m a n => by
    change ((B.toRestricted.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫
          (B.toRestricted.shift m a n).hom ≫
        (B.toRestricted.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)) ≫
        ((RestrictedCocontinuous.natTrans t).app m).app (G'.obj a ⊙ₗ n) =
      ((RestrictedCocontinuous.natTrans t).app (m ⊙ᵣ F'.obj a)).app n ≫
        (B'.toRestricted.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫
          (B'.toRestricted.shift m a n).hom ≫
            (B'.toRestricted.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)
    have h := NatTrans.congr_app
      ((RestrictedCocontinuous.natTrans t).naturality (m ⊴ᵣ θ.inv.app a)) n
    rw [NatTrans.comp_app, NatTrans.comp_app] at h
    rw [← reassoc_of% h]
    simp only [Category.assoc, NatTrans.naturality]
    rw [reassoc_of% (RestrictedCocontinuous.natTrans_comm t m a n)]
  map_id _ := RestrictedCocontinuous.hom_ext rfl
  map_comp _ _ := RestrictedCocontinuous.hom_ext rfl

/-- Changing the actions back gives the balanced functor that one started from. -/
theorem changeAction_symm [NatTrans.IsMonoidal θ.symm.hom] [NatTrans.IsMonoidal θ'.symm.hom]
    (B : RestrictedBalanced k F' G' M N L) :
    changeAction θ θ' (changeAction θ.symm θ'.symm B) = B := by
  let _ := Canon.restrictRightAction F' M
  let _ := Canon.restrictLeftAction G' N
  obtain ⟨T, h₁, h₂, b, _, _, _, _, _⟩ := B
  simp only [changeAction]
  congr 1
  funext m a n
  refine Iso.ext ?_
  change (T.map (m ⊴ᵣ θ.inv.app a)).app n ≫
    ((T.map (m ⊴ᵣ θ.hom.app a)).app n ≫ (b m a n).hom ≫ (T.obj m).map (θ'.inv.app a ⊵ₗ n)) ≫
      (T.obj m).map (θ'.hom.app a ⊵ₗ n) = (b m a n).hom
  simp only [Category.assoc, ← Functor.map_comp, ← MonoidalLeftAction.comp_actionHomLeft,
    ← NatTrans.comp_app_assoc, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id_app]
  simp
  exact (congrArg (_ ≫ ·) ((T.obj m).map_id _)).trans (Category.comp_id _)

/-- Changing the actions along isomorphisms is an equivalence on balanced functors cocontinuous in
each variable. -/
theorem isEquivalence_changeActionFunctor :
    (changeActionFunctor (k := k) (M := M) (N := N) (L := L) θ θ').IsEquivalence := by
  have : NatTrans.IsMonoidal θ.symm.hom := inferInstanceAs (NatTrans.IsMonoidal θ.inv)
  have : NatTrans.IsMonoidal θ'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal θ'.inv)
  let R := changeActionFunctor (k := k) (M := M) (N := N) (L := L) θ θ'
  have : R.Faithful := ⟨fun {B B'} t t' h => RestrictedCocontinuous.hom_ext
    (congrArg (fun s => RestrictedCocontinuous.natTrans s) h :)⟩
  have : R.Full := by
    refine ⟨fun {B B'} t => ?_⟩
    let τ : B.toRestricted.bifunctor ⟶ B'.toRestricted.bifunctor :=
      (RestrictedCocontinuous.natTrans t :)
    refine ⟨RestrictedCocontinuous.homMk τ fun m a n => ?_,
      RestrictedCocontinuous.hom_ext (by rfl)⟩
    have h : ((B.toRestricted.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫
          (B.toRestricted.shift m a n).hom ≫
          (B.toRestricted.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n)) ≫
          (τ.app m).app (G'.obj a ⊙ₗ n) =
        (τ.app (m ⊙ᵣ F'.obj a)).app n ≫
          (B'.toRestricted.bifunctor.map (m ⊴ᵣ θ.inv.app a)).app n ≫
            (B'.toRestricted.shift m a n).hom ≫
              (B'.toRestricted.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n) :=
      RestrictedCocontinuous.natTrans_comm t m a n
    have hn := NatTrans.congr_app (τ.naturality (m ⊴ᵣ θ.inv.app a)) n
    rw [NatTrans.comp_app, NatTrans.comp_app] at hn
    rw [← reassoc_of% hn] at h
    simp only [Category.assoc, NatTrans.naturality] at h
    rw [cancel_epi] at h
    rw [← cancel_mono ((B'.toRestricted.bifunctor.obj m).map (θ'.hom.app a ⊵ₗ n))]
    simpa only [Category.assoc] using h
  have : R.EssSurj := by
    refine ⟨fun B => ⟨⟨changeAction θ.symm θ'.symm B.toRestricted, B.property⟩, ⟨eqToIso ?_⟩⟩⟩
    exact ObjectProperty.FullSubcategory.ext (changeAction_symm θ θ' B.toRestricted)
  exact { }

/-- A balanced Deligne–Kelly product for restricted actions stays one when the actions are
changed along monoidal isomorphisms. -/
theorem isBalancedDeligneKellyProduct_changeAction (B : RestrictedBalanced k F G M N L)
    (h : letI := Canon.restrictRightAction F M; letI := Canon.restrictLeftAction G N;
      B.IsBalancedDeligneKellyProduct) :
    letI := Canon.restrictRightAction F' M
    letI := Canon.restrictLeftAction G' N
    (changeAction θ θ' B).IsBalancedDeligneKellyProduct := by
  have hc : Canon.IsCocontinuousBilinear k B.bifunctor :=
    letI := Canon.restrictRightAction F M
    letI := Canon.restrictLeftAction G N
    h.isCocontinuousBilinear
  have hp : IsLocallyPresentable.{v} L :=
    letI := Canon.restrictRightAction F M
    letI := Canon.restrictLeftAction G N
    h.isLocallyPresentable
  let post (L' : Type (max u (v + 1))) [Category.{v} L'] [Preadditive L'] [Linear k L'] :
      Canon.CocontinuousLinearFunctor k L L' ⥤ RestrictedCocontinuous k F G M N L' :=
    letI := Canon.restrictRightAction F M
    letI := Canon.restrictLeftAction G N
    Canon.BalancedFunctor.cocontinuousPostcomp (B := B) hc L'
  have hpost : ∀ (L' : Type (max u (v + 1))) [Category.{v} L'] [Preadditive L'] [Linear k L']
      [IsLocallyPresentable.{v} L'], (post L').IsEquivalence :=
    letI := Canon.restrictRightAction F M
    letI := Canon.restrictLeftAction G N
    h.isEquivalence
  let _ := Canon.restrictRightAction F' M
  let _ := Canon.restrictLeftAction G' N
  refine ⟨hp, hc, fun L' _ _ _ _ => ?_⟩
  have := hpost L'
  have := isEquivalence_changeActionFunctor (k := k) (M := M) (N := N) (L := L') θ θ'
  refine Functor.isEquivalence_of_iso (F := post L' ⋙ changeActionFunctor θ θ')
    (NatIso.ofComponents (fun T => ObjectProperty.isoMk _
      { hom := { toNatTrans := 𝟙 _, comm := ?_ }
        inv := { toNatTrans := 𝟙 _, comm := ?_ }
        hom_inv_id := Canon.BalancedFunctor.hom_ext (Category.comp_id _)
        inv_hom_id := Canon.BalancedFunctor.hom_ext (Category.comp_id _) }) fun {T T'} f => ?_)
  · intro m a n
    change (_ ≫ T.obj.map _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ T.obj.map (_ ≫ _ ≫ _)
    simp only [Category.comp_id, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (T.obj.map_comp _ _).symm).trans (T.obj.map_comp _ _).symm)
  · intro m a n
    change T.obj.map (_ ≫ _ ≫ _) ≫ 𝟙 _ = 𝟙 _ ≫ _ ≫ T.obj.map _ ≫ _
    simp only [Category.comp_id, Category.id_comp]
    exact ((congrArg (_ ≫ ·) (T.obj.map_comp _ _).symm).trans (T.obj.map_comp _ _).symm).symm
  · ext m n
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end BraidedDualizability
