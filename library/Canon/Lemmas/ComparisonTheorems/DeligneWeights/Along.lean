/-
Pull-backs of canonical resolutions along continuous maps.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Godement

/-!
# Pull-backs of canonical resolutions

A map of presheaves over a continuous map gives maps of their canonical resolutions, which commute
with the differentials and with composition.

## Main results

* `FurtherNotions.Godement.along_comp`: pull-backs of families of germs along composites.
* `FurtherNotions.Godement.differential_along`
-/

open CategoryTheory Opposite TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherNotions.Godement

variable {R S T : TopCat.{0}}

/-- In a composite of four morphisms the two in the middle may be replaced by two others with the
same composite. -/
lemma comp_comp_comp {C : Type*} [Category* C] {a b c c' d e : C} (u : a ⟶ b) {v : b ⟶ c}
    {w : c ⟶ d} {v' : b ⟶ c'} {w' : c' ⟶ d} (x : d ⟶ e) (h : v ≫ w = v' ≫ w') :
    (u ≫ v) ≫ w ≫ x = (u ≫ v') ≫ w' ≫ x := by
  simp only [Category.assoc, reassoc_of% h]

instance additive_power (n : ℕ) : (power (S := S) n).Additive := by
  induction n with
  | zero => exact inferInstanceAs (𝟭 _).Additive
  | succ n ih => exact inferInstanceAs (power n ⋙ germs S).Additive

/-- The pull-back of families of germs, formed once more. -/
lemma along_succ (f : S ⟶ T) {A : Coefficients T} {B : Coefficients S}
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) (n : ℕ) :
    along f φ (n + 1) = (germs T).map (along f φ n) ≫ (pushGerms f).app ((power n).obj B) :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (pushGerms f).app ((power n).obj B)) ((germs T).map_comp _ _).symm)

/-- The pull-back of germs along a composite is the composite of the pull-backs. -/
lemma pushGerms_comp (f : R ⟶ S) (g : S ⟶ T) (F : Coefficients R) :
    (pushGerms g).app ((Presheaf.pushforward _ f).obj F) ≫
        (Presheaf.pushforward _ g).map ((pushGerms f).app F) = (pushGerms (f ≫ g)).app F := by
  ext V s : 3
  funext x
  exact (congrArg (fun h => h.hom (s ⟨g (f x.1), x.2⟩))
    (Presheaf.stalkPushforward.comp _ F f g x.1)).symm

/-- The families of germs of a composite. -/
lemma along_comp (f : R ⟶ S) (g : S ⟶ T) {A : Coefficients T} {B : Coefficients S}
    {C : Coefficients R} (φ : A ⟶ (Presheaf.pushforward _ g).obj B)
    (ψ : B ⟶ (Presheaf.pushforward _ f).obj C) (n : ℕ) :
    along g φ n ≫ (Presheaf.pushforward _ g).map (along f ψ n) =
      along (f ≫ g) (φ ≫ (Presheaf.pushforward _ g).map ψ) n := by
  induction n with
  | zero =>
    exact (congrArg₂ (· ≫ ·) (Category.comp_id φ)
      (congrArg (Presheaf.pushforward _ g).map (Category.comp_id ψ))).trans
        (Category.comp_id (φ ≫ (Presheaf.pushforward _ g).map ψ)).symm
  | succ n ih =>
    rw [along_succ, along_succ, along_succ, Functor.map_comp]
    exact (comp_comp_comp _ _ ((pushGerms g).naturality (along f ψ n)).symm).trans
      (congrArg₂ (· ≫ ·) (((germs T).map_comp _ _).symm.trans (congrArg (germs T).map ih))
        (pushGerms_comp f g ((power n).obj C)))

/-- A map of the coefficients may be applied before the pull-back of the families of germs. -/
lemma map_along (f : S ⟶ T) {A A' : Coefficients T} {B : Coefficients S} (u : A' ⟶ A)
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) (n : ℕ) :
    (power n).map u ≫ along f φ n = along f (u ≫ φ) n :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (push f n).app B) ((power n).map_comp _ _).symm)

/-- A map of the coefficients may be applied after the pull-back of the families of germs. -/
lemma along_map (f : S ⟶ T) {A : Coefficients T} {B B' : Coefficients S}
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) (w : B ⟶ B') (n : ℕ) :
    along f φ n ≫ (Presheaf.pushforward _ f).map ((power n).map w) =
      along f (φ ≫ (Presheaf.pushforward _ f).map w) n := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((power n).map φ ≫ ·) ((push f n).naturality w).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (push f n).app B') ((power n).map_comp _ _).symm)

/-- The pull-back along a continuous map commutes with the differentials. -/
lemma differential_along (f : S ⟶ T) {A : Coefficients T} {B : Coefficients S}
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) (n : ℕ) :
    (differential n).app A ≫ along f φ (n + 1) =
      along f φ n ≫ (Presheaf.pushforward _ f).map ((differential n).app B) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (push f (n + 1)).app B) ((differential n).naturality φ).symm).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg ((power n).map φ ≫ ·) (differential_push f n B)).trans (Category.assoc _ _ _).symm)

/-- The germs of a pulled back section are the pull-backs of its germs. -/
lemma toGerms_along (f : S ⟶ T) {A : Coefficients T} {B : Coefficients S}
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) : (toGerms T).app A ≫ along f φ 1 =
      φ ≫ (Presheaf.pushforward _ f).map ((toGerms S).app B) := by
  have h := differential_along f φ 0
  rw [differential_zero, differential_zero] at h
  exact h.trans (congrArg (· ≫ (Presheaf.pushforward _ f).map ((toGerms S).app B))
    (Category.comp_id φ))

end FurtherNotions.Godement
