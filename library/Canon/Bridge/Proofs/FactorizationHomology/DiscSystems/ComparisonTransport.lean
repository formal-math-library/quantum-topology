/-
Comparisons of values on systems of discs moved along homotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Moving comparisons

A comparison over a map of systems moves along a homotopy of maps of systems, for instance along a
path of the family at which an orbit is taken.

* `DiscSystem.Comparison.moveHomotopy`
* `DiscSystem.Comparison.movePath`
-/

open CategoryTheory MonoidalCategory Canon
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uZ uA vA uE vE uF vF

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']

/-- Transport along the classes of a homotopy, as an isomorphism of values. -/
def Value.homotopyIso (V : Value T A E') {r : ℕ} {f g : C(S.Y r, T.Y r)}
    (H : f.Homotopy g) :
    FundamentalGroupoid.map f ⋙ V r ≅ FundamentalGroupoid.map g ⋙ V r :=
  Functor.isoWhiskerRight (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)) (V r)

variable [MonoidalCategory A] {V : Value S A E} {V' : Value T A E'} {O : Ops V} {O' : Ops V'}
  {φ ψ : Map S T} {Φ Ψ : E ⥤ E'}

namespace Comparison

omit [MonoidalCategory A] in
/-- An operation, followed by transport, is transport followed by the operation. -/
theorem move_comm {p q : ℕ} {c : DiscConfiguration p q} {x x' : T.Y q} (γ : Path x x')
    {z z' : T.Y p}
    (δ : Path z z') (hz : z = T.pre c x) (hz' : z' = T.pre c x') (h : ∀ t, δ t = T.pre c (γ t))
    {X : Fin p → A} {Y : Fin q → A} (o : ∀ y : T.Y q, V'.obj (T.pre c y) X ⟶ V'.obj y Y)
    (nat : ∀ {y y' : T.Y q} (ε : Path y y'),
      (V'.transport (ε.map (T.pre c).continuous) X).hom ≫ o y' =
        o y ≫ (V'.transport ε Y).hom) :
    (V'.cast hz rfl).hom ≫ o x ≫ (V'.transport γ Y).hom =
      (V'.transport δ X).hom ≫ (V'.cast hz' rfl).hom ≫ o x' := by
  rw [← nat γ, ← Category.assoc, ← Category.assoc,
    V'.transport_cast δ (γ.map (T.pre c).continuous) hz hz' h X]

/-- A comparison moved along a homotopy of maps of systems. -/
def moveHomotopy (κ : Comparison O O' φ Φ) (H : ∀ r, (φ.toMap r).Homotopy (ψ.toMap r))
    (hH : ∀ {s r : ℕ} (c : DiscConfiguration s r) (y : S.Y r) (t : I),
      H s (t, S.pre c y) = T.pre c (H r (t, y))) :
    Comparison O O' ψ Φ where
  app r := κ.app r ≪≫ V'.homotopyIso (H r)
  relabel_comm {r} τ e X := by
    have h := move_comm (V' := V') ((H r).evalAt e)
      ((H r).evalAt (S.pre (DiscConfiguration.relabel τ) e)) (φ.toMap_pre _ e) (ψ.toMap_pre _ e)
      (fun t ↦ hH _ e t) (fun y ↦ (O'.relabelAt τ y X).hom)
      fun {y y'} ε ↦ congr_app ((O'.relabel τ).hom.naturality (X := ⟨y⟩) (Y := ⟨y'⟩)
        (Path.Homotopic.Quotient.mk ε)) X
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (κ.relabel_comm τ e X))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_
    exact (Category.assoc _ _ _).symm
  fuse_comm {r} e X := by
    have h := move_comm (V' := V') ((H (r + 1)).evalAt e)
      ((H (r + 2)).evalAt (S.pre (DiscConfiguration.pair r) e)) (φ.toMap_pre _ e)
      (ψ.toMap_pre _ e) (fun t ↦ hH _ e t) (fun y ↦ (O'.fuseAt y X).hom)
      fun {y y'} ε ↦ congr_app ((O'.fuse r).hom.naturality (X := ⟨y⟩) (Y := ⟨y'⟩)
        (Path.Homotopic.Quotient.mk ε)) X
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (κ.fuse_comm e X))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_
    exact (Category.assoc _ _ _).symm
  unit_comm {r} e X := by
    have h := move_comm (V' := V') ((H (r + 1)).evalAt e)
      ((H r).evalAt (S.pre (DiscConfiguration.drop r) e)) (φ.toMap_pre _ e)
      (ψ.toMap_pre _ e) (fun t ↦ hH _ e t) (fun y ↦ (O'.unitAt y X).hom)
      fun {y y'} ε ↦ congr_app ((O'.unit r).hom.naturality (X := ⟨y⟩) (Y := ⟨y'⟩)
        (Path.Homotopic.Quotient.mk ε)) X
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (κ.unit_comm e X))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans ?_
    exact (Category.assoc _ _ _).symm

end Comparison

/-- The paths of the smaller discs inside a moving family. -/
def orbitHomotopy {n : ℕ} {y y' : T.Y n} (δ : Path y y') (r : ℕ) :
    ((T.orbitMap y).toMap r).Homotopy ((T.orbitMap y').toMap r) where
  toFun p := T.pre p.2 (δ p.1)
  continuous_toFun := T.continuous_pre.comp
    (continuous_snd.prodMk (δ.continuous.comp continuous_fst))
  map_zero_left c := congrArg (T.pre c) δ.source
  map_one_left c := congrArg (T.pre c) δ.target

/-- A comparison on the configurations inside one family moved along a path of that family. -/
def Comparison.movePath {n : ℕ} {V : Value (conf n) A E} {O : Ops V} {y y' : T.Y n}
    (κ : Comparison O O' (T.orbitMap y) Φ) (δ : Path y y') :
    Comparison O O' (T.orbitMap y') Φ :=
  κ.moveHomotopy (fun r ↦ orbitHomotopy δ r) fun c d t ↦ (T.pre_pre c d (δ t)).symm

/-- The orbit of a family inside a family is the composite of the orbits. -/
theorem orbitMap_comp {n m : ℕ} (c : DiscConfiguration n m) (y : T.Y m) :
    ((conf m).orbitMap c).comp (T.orbitMap y) = T.orbitMap (T.pre c y) := by
  have h : (((conf m).orbitMap c).comp (T.orbitMap y)).toMap =
      (T.orbitMap (T.pre c y)).toMap :=
    funext fun r ↦ ContinuousMap.ext fun d ↦ (T.pre_pre d c y).symm
  generalize hM : ((conf m).orbitMap c).comp (T.orbitMap y) = M at h ⊢
  cases M
  subst h
  rfl

end FactorizationHomology.Bridge.DiscSystem

end
