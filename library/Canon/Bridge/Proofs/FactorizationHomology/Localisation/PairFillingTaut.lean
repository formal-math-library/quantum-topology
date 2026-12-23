/-
Cocones filled by pairs at an object of the class.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ImageLegs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Extend
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.PairFilling

/-!
# Pairing at an object over which a cocone is filled

Let the pairs be given on a larger class which has `M` as a member.  The cocone over `M` filled by
pairs is then the taut cocone of `Φ M` composed with pairing at `M`.

* `DiskFunctor.PairedFunctor.restrict`: pairs on a smaller class.
* `DiskFunctor.PairedFunctor.pairWith`: pairing at an object followed by a morphism.
* `DiskFunctor.PairedFunctor.pullTautIso`: the comparison.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PairedFunctor

universe w vC uC vC' uC'

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {hC' : ContinuousComp C'} {P : C → Prop} {P' P'' : C' → Prop}
  {W : DiskFunctor.{w, w + 1} hC P} {Φ : C' ⥤ C} {hP : ∀ U, P'' U → P (Φ.obj U)}
  {A : {D : C // P D}} (Ψ : PairedFunctor W Φ hP A) (h₀ : ∀ U, P' U → P'' U)
  (hΦ : ∀ X Y : C', Continuous fun f : X ⟶ Y => Φ.map f)

/-- The pairs on a smaller class. -/
abbrev restrict : PairedFunctor W Φ (P' := P') (fun U h => hP U (h₀ U h)) A where
  functor := Ψ.functor
  continuous_map := Ψ.continuous_map
  mem U h := Ψ.mem U (h₀ U h)
  fst := Ψ.fst
  snd := Ψ.snd
  isEquivalence U := Ψ.isEquivalence ⟨U.1, h₀ U.1 U.2⟩

/-- Pairing at an object, then a morphism of the pair. -/
abbrev pairWith (M : {U : C' // P'' U}) {B : {D : C // P D}} (g : Ψ.functor.obj M.1 ⟶ B.1) :
    W.obj (comapObj Φ hP M) ⥤ W.obj A ⥤ W.obj B :=
  (Ψ.filling (hC' := hC') hΦ).fill M ⋙
    (Functor.whiskeringRight _ _ _).obj ((W.map (Ψ.over M) B).obj ⟨g⟩)

variable (M : {U : C' // P'' U}) {B : {D : C // P D}} (g : Ψ.functor.obj M.1 ⟶ B.1)

/-- The comparison of the legs at a map to `M`. -/
def pullTautLeg (D : {U : C' // P' U}) (f : D.1 ⟶ M.1) :
    (Ψ.filling (hC' := hC') hΦ).fill ⟨D.1, h₀ D.1 D.2⟩ ⋙
        (Functor.whiskeringRight _ _ _).obj
          ((W.map (Ψ.over ⟨D.1, h₀ D.1 D.2⟩) B).obj ⟨Ψ.functor.map f ≫ g⟩) ≅
      (W.map (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩) (comapObj Φ hP M)).obj ⟨Φ.map f⟩ ⋙
        Ψ.pairWith (hC' := hC') hΦ M g :=
  Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso
      (W.mapComp (D := Ψ.over ⟨D.1, h₀ D.1 D.2⟩) (D' := Ψ.over M) (D'' := B)
        (Ψ.functor.map f) g (Ψ.functor.map f ≫ g) rfl)) ≪≫
    Functor.isoWhiskerRight
      ((Ψ.filling (hC' := hC') hΦ).square (D := ⟨D.1, h₀ D.1 D.2⟩) (D' := M) f)
      ((Functor.whiskeringRight _ _ _).obj ((W.map (Ψ.over M) B).obj ⟨g⟩))

theorem pullTautLeg_hom_app (D : {U : C' // P' U}) (f : D.1 ⟶ M.1)
    (x : W.obj (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩)) (a : W.obj A) :
    ((Ψ.pullTautLeg h₀ hΦ M g D f).hom.app x).app a =
      (W.mapComp (D := Ψ.over ⟨D.1, h₀ D.1 D.2⟩) (D' := Ψ.over M) (D'' := B) (Ψ.functor.map f) g
          (Ψ.functor.map f ≫ g) rfl).hom.app
            ((((Ψ.filling (hC' := hC') hΦ).fill ⟨D.1, h₀ D.1 D.2⟩).obj x).obj a) ≫
        ((W.map (Ψ.over M) B).obj ⟨g⟩).map
          ((((Ψ.filling (hC' := hC') hΦ).square (D := ⟨D.1, h₀ D.1 D.2⟩) (D' := M) f).hom.app
            x).app a) :=
  rfl

/-- **The cocone filled by pairs over an object of the larger class is the taut cocone composed
with pairing at that object.** -/
def pullTautIso :
    ((Ψ.restrict h₀).filling (hC' := hC') hΦ).pull
        (PathCocone.comap Ψ.functor Ψ.continuous_map (fun U h => Ψ.mem U (h₀ U h))
          ((W.tautCocone B).precomp g)) ≅
      (PathCocone.comap Φ hΦ (fun U h => hP U (h₀ U h))
          (W.tautCocone (comapObj Φ hP M))).postcomp (Ψ.pairWith (hC' := hC') hΦ M g) :=
  PathCocone.isoMk (Ψ.pullTautLeg h₀ hΦ M g)
    (fun {D D'} a f' f w => by
      ext x p
      exact comm a f' f w x p)
    (fun D {f f'} γ => by
      ext x p
      exact move D γ x p)
where
  comm {D D' : {U : C' // P' U}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M.1) (f : D.1 ⟶ M.1)
      (w : a ≫ f' = f) (x : W.obj (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩)) (p : W.obj A) :
      ((Ψ.pullTautLeg h₀ hΦ M g D f).hom.app x).app p ≫
          (((W.map (Ψ.over M) B).obj ⟨g⟩).map
              ((((Ψ.filling (hC' := hC') hΦ).fill M).map
                ((W.mapComp (D := comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩)
                    (D' := comapObj Φ hP ⟨D'.1, h₀ D'.1 D'.2⟩) (D'' := comapObj Φ hP M)
                    (Φ.map a) (Φ.map f') (Φ.map f)
                    ((Φ.map_comp a f').symm.trans (congrArg Φ.map w))).hom.app x)).app p) ≫
            𝟙 _) =
        ((W.mapComp (D := Ψ.over ⟨D.1, h₀ D.1 D.2⟩) (D' := Ψ.over ⟨D'.1, h₀ D'.1 D'.2⟩)
              (D'' := B) (Ψ.functor.map a) (Ψ.functor.map f' ≫ g) (Ψ.functor.map f ≫ g)
              (by rw [← w, Ψ.functor.map_comp, Category.assoc])).hom.app
              ((((Ψ.filling (hC' := hC') hΦ).fill ⟨D.1, h₀ D.1 D.2⟩).obj x).obj p) ≫
            ((W.map (Ψ.over ⟨D'.1, h₀ D'.1 D'.2⟩) B).obj ⟨Ψ.functor.map f' ≫ g⟩).map
              ((((Ψ.filling (hC' := hC') hΦ).square (D := ⟨D.1, h₀ D.1 D.2⟩)
                (D' := ⟨D'.1, h₀ D'.1 D'.2⟩) a).hom.app x).app p)) ≫
          ((Ψ.pullTautLeg h₀ hΦ M g D' f').hom.app
            (((W.map (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩)
              (comapObj Φ hP ⟨D'.1, h₀ D'.1 D'.2⟩)).obj ⟨Φ.map a⟩).obj x)).app p := by
    let T := Ψ.filling (hC' := hC') hΦ
    let D₁ : {U : C' // P'' U} := ⟨D.1, h₀ D.1 D.2⟩
    let D₁' : {U : C' // P'' U} := ⟨D'.1, h₀ D'.1 D'.2⟩
    let t := ((T.fill D₁).obj x).obj p
    let Wg := (W.map (Ψ.over M) B).obj ⟨g⟩
    have hassoc := W.mapComp_assoc (D₀ := Ψ.over D₁) (D₁ := Ψ.over D₁') (D₂ := Ψ.over M) (D₃ := B)
      (Ψ.functor.map a) (Ψ.functor.map f') g (Ψ.functor.map f) (Ψ.functor.map f' ≫ g)
      (Ψ.functor.map f ≫ g) ((Ψ.functor.map_comp a f').symm.trans (congrArg Ψ.functor.map w))
      rfl rfl (by rw [← w, Ψ.functor.map_comp, Category.assoc]) t
    have hn := (W.mapComp (D := Ψ.over D₁') (D' := Ψ.over M) (D'' := B) (Ψ.functor.map f') g
      (Ψ.functor.map f' ≫ g) rfl).hom.naturality
        (((T.square (D := D₁) (D' := D₁') a).hom.app x).app p)
    have hsq := ((congrArg (_ ≫ ·) (Wg.map_comp _ _).symm).trans (Wg.map_comp _ _).symm).trans
      ((congrArg Wg.map (T.square_comp (D := D₁) (D' := D₁') (D'' := M) a f' f w x p)).trans
        (Wg.map_comp _ _))
    rw [pullTautLeg_hom_app, pullTautLeg_hom_app]
    exact commChain hassoc hn hsq
  move (D : {U : C' // P' U}) {f f' : D.1 ⟶ M.1} (γ : Path f f')
      (x : W.obj (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩)) (p : W.obj A) :
      ((W.map (Ψ.over ⟨D.1, h₀ D.1 D.2⟩) B).map (X := ⟨Ψ.functor.map f ≫ g⟩)
          (Y := ⟨Ψ.functor.map f' ≫ g⟩) (Path.Homotopic.Quotient.mk
            (pathPostcomp hC (γ.map (Ψ.continuous_map D.1 M.1)) g rfl rfl))).app
            ((((Ψ.filling (hC' := hC') hΦ).fill ⟨D.1, h₀ D.1 D.2⟩).obj x).obj p) ≫
          ((Ψ.pullTautLeg h₀ hΦ M g D f').hom.app x).app p =
        ((Ψ.pullTautLeg h₀ hΦ M g D f).hom.app x).app p ≫
          ((W.map (Ψ.over M) B).obj ⟨g⟩).map
            ((((Ψ.filling (hC' := hC') hΦ).fill M).map
              (((W.map (comapObj Φ hP ⟨D.1, h₀ D.1 D.2⟩) (comapObj Φ hP M)).map
                (X := ⟨Φ.map f⟩) (Y := ⟨Φ.map f'⟩)
                (Path.Homotopic.Quotient.mk (γ.map (hΦ D.1 M.1)))).app x)).app p) := by
    let T := Ψ.filling (hC' := hC') hΦ
    let D₁ : {U : C' // P'' U} := ⟨D.1, h₀ D.1 D.2⟩
    let Wg := (W.map (Ψ.over M) B).obj ⟨g⟩
    have hl := W.mapComp_left (D := Ψ.over D₁) (D' := Ψ.over M) (D'' := B)
      (γ.map (Ψ.continuous_map D.1 M.1)) g (rfl : Ψ.functor.map f ≫ g = _)
      (rfl : Ψ.functor.map f' ≫ g = _) (((T.fill D₁).obj x).obj p)
    have hsq := (Wg.map_comp _ _).symm.trans
      ((congrArg Wg.map (T.square_path (D := D₁) (D' := M) γ x p)).trans (Wg.map_comp _ _))
    rw [pullTautLeg_hom_app, pullTautLeg_hom_app]
    exact moveChain hl hsq
  commChain {X : Type _} [Category X] {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : X} {mf : o₀ ⟶ o₁} {sf : o₁ ⟶ o₂}
      {sm : o₂ ⟶ o₃} {mμ : o₁ ⟶ o₄} {sa : o₄ ⟶ o₅} {sf' : o₅ ⟶ o₃} {μ' : o₀ ⟶ o₆}
      {mf'₀ : o₆ ⟶ o₄} {o₇ : X} {Wsa : o₆ ⟶ o₇} {mf' : o₇ ⟶ o₅} (hassoc : mf ≫ mμ = μ' ≫ mf'₀)
      (hn : Wsa ≫ mf' = mf'₀ ≫ sa) (hsq : mμ ≫ sa ≫ sf' = sf ≫ sm) :
      (mf ≫ sf) ≫ sm ≫ 𝟙 o₃ = (μ' ≫ Wsa) ≫ mf' ≫ sf' := by
    simp only [Category.assoc, Category.comp_id]
    rw [reassoc_of% hn, ← reassoc_of% hassoc, hsq]
  moveChain {X : Type _} [Category X] {o₀ o₁ o₂ o₃ o₄ o₅ : X} {π : o₀ ⟶ o₁} {m' : o₁ ⟶ o₂}
      {s' : o₂ ⟶ o₃} {m : o₀ ⟶ o₄} {π' : o₄ ⟶ o₂} {s : o₄ ⟶ o₅} {σ : o₅ ⟶ o₃}
      (hl : π ≫ m' = m ≫ π') (hsq : π' ≫ s' = s ≫ σ) :
      π ≫ m' ≫ s' = (m ≫ s) ≫ σ := by
    rw [reassoc_of% hl, hsq, Category.assoc]

end FactorizationHomology.Bridge.DiskFunctor.PairedFunctor

end
