/-
Pairs of 2-morphisms folded by a map of pairs, and whiskering followed by composition.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionCorner
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepBijection

/-!
# Folding pairs of 2-morphisms

A map of pairs `G : X ⊗ X ⟶ X` composes a pair of 2-morphisms to one. Whiskering by a fixed arrow
and then composing with a fixed 2-morphism is natural in maps, so it commutes with this
composition.

## Main definitions

* `HigherFusion.productSpan`: pairs, folded.
* `HigherFusion.pairedArrows`: the composition of 2-morphisms between two pairs of arrows.
* `HigherFusion.whiskerCompose`: whiskering, then composition.

## Main results

* `HigherFusion.whiskerComposeMapIso`: it is natural in a map.
* `HigherFusion.nonempty_pairedArrows_whiskerCompose`: it commutes with folding.
* `HigherFusion.nonempty_pairedArrows_moduleAction`: so does whiskering by an arrow, then acting.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Category

variable {A B D K E A' B' D' K' E' : Type*} [Category A] [Category B] [Category D] [Category K]
  [Category E] [Category A'] [Category B'] [Category D'] [Category K'] [Category E']

/-- Whiskering followed by composition is natural in squares of the two compositions. -/
def whiskerThenMapIso {Φ : A × B ⥤ D} {Ψ : D × K ⥤ E} {Φ' : A' × B' ⥤ D'} {Ψ' : D' × K' ⥤ E'}
    {U : A ⥤ A'} {V : B ⥤ B'} {W : D ⥤ D'} {L : K ⥤ K'} {Z : E ⥤ E'}
    (sqΦ : U.prod V ⋙ Φ' ≅ Φ ⋙ W) (sqΨ : W.prod L ⋙ Ψ' ≅ Ψ ⋙ Z) (b : B) (d : K) :
    U ⋙ whiskerThen Φ' Ψ' (V.obj b) (L.obj d) ≅ whiskerThen Φ Ψ b d ⋙ Z :=
  NatIso.ofComponents
    (fun x => Ψ'.mapIso ((sqΦ.app (x, b)).prod (Iso.refl _)) ≪≫ sqΨ.app (Φ.obj (x, b), d))
    fun {x y} f => by
      have h₁ := sqΦ.hom.naturality (Prod.mkHom f (𝟙 b) : (x, b) ⟶ (y, b))
      have h₂ := sqΨ.hom.naturality
        (Prod.mkHom (Φ.map (Prod.mkHom f (𝟙 b))) (𝟙 d) : (Φ.obj (x, b), d) ⟶ (Φ.obj (y, b), d))
      have k : Ψ'.map (Prod.mkHom (Φ'.map (Prod.mkHom (U.map f) (𝟙 (V.obj b)))) (𝟙 (L.obj d))) ≫
            Ψ'.map (Prod.mkHom (sqΦ.hom.app (y, b)) (𝟙 (L.obj d))) =
          Ψ'.map (Prod.mkHom (sqΦ.hom.app (x, b)) (𝟙 (L.obj d))) ≫
            (W.prod L ⋙ Ψ').map (Prod.mkHom (Φ.map (Prod.mkHom f (𝟙 b))) (𝟙 d)) :=
        (Ψ'.map_comp _ _).symm.trans ((congrArg Ψ'.map (Prod.ext (by simpa using h₁)
          (by simp))).trans (Ψ'.map_comp _ _))
      change Ψ'.map (Prod.mkHom (Φ'.map (Prod.mkHom (U.map f) (𝟙 (V.obj b)))) (𝟙 (L.obj d))) ≫
          Ψ'.map (Prod.mkHom (sqΦ.hom.app (y, b)) (𝟙 (L.obj d))) ≫
            sqΨ.hom.app (Φ.obj (y, b), d) =
        (Ψ'.map (Prod.mkHom (sqΦ.hom.app (x, b)) (𝟙 (L.obj d))) ≫
            sqΨ.hom.app (Φ.obj (x, b), d)) ≫
          Z.map (Ψ.map (Prod.mkHom (Φ.map (Prod.mkHom f (𝟙 b))) (𝟙 d)))
      rw [reassoc_of% k, Category.assoc]
      exact congrArg (Ψ'.map _ ≫ ·) h₂

end Category

section Whisker

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  (hX' : IsCompleteNFoldSegal X') {x y z : X.Obj} {a a' : (X.homSpace x y).Obj}
  {b b' : (X.homSpace y z).Obj} {d d' c : (X.homSpace x z).Obj}
  (τ : (arrowSpan hX x y z).Point a b d) (τ' : (arrowSpan hX x y z).Point a' b' d')
  (k : hoCat ((X.homSpace y z).homSpace b b')) (e : hoCat ((X.homSpace x z).homSpace d' c))

/-- **Whiskering a 2-morphism by a fixed one, then composing with another.** -/
abbrev whiskerCompose : hoCat ((X.homSpace x y).homSpace a a') ⥤
    hoCat ((X.homSpace x z).homSpace d c) :=
  whiskerThen ((arrowSpan hX x y z).comp τ τ')
    (compFunctor (isCompleteNFoldSegal_homSpace hX x z) d d' c) k e

/-- **Whiskering then composing is natural in a map.** -/
def whiskerComposeMapIso (F : X ⟶ X') :
    hoCat.map (homSpaceMap (homSpaceMap F x y) a a') ⋙
        whiskerCompose hX' (pointImage hX hX' F τ) (pointImage hX hX' F τ')
          ((hoCat.map (homSpaceMap (homSpaceMap F y z) b b')).obj k)
          ((hoCat.map (homSpaceMap (homSpaceMap F x z) d' c)).obj e) ≅
      whiskerCompose hX τ τ' k e ⋙ hoCat.map (homSpaceMap (homSpaceMap F x z) d c) :=
  whiskerThenMapIso (compMapIso₂ hX hX' F τ τ')
    (compFunctorMapIso (isCompleteNFoldSegal_homSpace hX x z)
      (isCompleteNFoldSegal_homSpace hX' _ _) (homSpaceMap F x z) d d' c) k e

end Whisker

section Paired

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)

include hX in
/-- The two projections of the pairs form a pair span. -/
theorem isPairSpan_projections : IsPairSpan (fst X X) (snd X X) :=
  ⟨(hX.tensor hX).1, hX, hX, fun K => by
    rw [CartesianMonoidalCategory.lift_fst_snd]
    exact isWeakEquivalence_of_isIso _⟩

variable (G : X ⊗ X ⟶ X)

/-- **Pairs, folded by a map.** -/
def productSpan : CompSpan (n := n + 1) X X X :=
  ⟨X ⊗ X, fst X X, snd X X, G, isPairSpan_projections hX⟩

variable {a b : (X ⊗ X).Obj} (f f' : ((X ⊗ X).homSpace a b).Obj)

/-- **The composite of 2-morphisms between two pairs of arrows.** -/
abbrev pairedArrows :
    hoCat ((X.homSpace (objMap (fst X X) a) (objMap (fst X X) b)).homSpace
        (objMap (homSpaceMap (fst X X) a b) f) (objMap (homSpaceMap (fst X X) a b) f')) ×
      hoCat ((X.homSpace (objMap (snd X X) a) (objMap (snd X X) b)).homSpace
        (objMap (homSpaceMap (snd X X) a b) f) (objMap (homSpaceMap (snd X X) a b) f')) ⥤
    hoCat ((X.homSpace (objMap G a) (objMap G b)).homSpace
      (objMap (homSpaceMap G a b) f) (objMap (homSpaceMap G a b) f')) :=
  spanComp ((isPairSpan_projections hX).homSpace a b |>.homSpace f f')
    (homSpaceMap (homSpaceMap G a b) f f')

variable {a b c : (X ⊗ X).Obj} {f f' : ((X ⊗ X).homSpace a b).Obj}
  {g g' : ((X ⊗ X).homSpace b c).Obj} {d d' t : ((X ⊗ X).homSpace a c).Obj}

/-- **Whiskering then composing commutes with folding.** -/
theorem nonempty_pairedArrows_whiskerCompose
    (τ : (arrowSpan (hX.tensor hX) a b c).Point f g d)
    (τ' : (arrowSpan (hX.tensor hX) a b c).Point f' g' d')
    (k : hoCat (((X ⊗ X).homSpace b c).homSpace g g'))
    (e : hoCat (((X ⊗ X).homSpace a c).homSpace d' t)) :
    Nonempty ((whiskerCompose hX (pointImage (hX.tensor hX) hX (fst X X) τ)
          (pointImage (hX.tensor hX) hX (fst X X) τ')
          ((hoCat.map (homSpaceMap (homSpaceMap (fst X X) b c) g g')).obj k)
          ((hoCat.map (homSpaceMap (homSpaceMap (fst X X) a c) d' t)).obj e)).prod
        (whiskerCompose hX (pointImage (hX.tensor hX) hX (snd X X) τ)
          (pointImage (hX.tensor hX) hX (snd X X) τ')
          ((hoCat.map (homSpaceMap (homSpaceMap (snd X X) b c) g g')).obj k)
          ((hoCat.map (homSpaceMap (homSpaceMap (snd X X) a c) d' t)).obj e)) ⋙
        pairedArrows hX G d t ≅
      pairedArrows hX G f f' ⋙ whiskerCompose hX (pointImage (hX.tensor hX) hX G τ)
        (pointImage (hX.tensor hX) hX G τ')
        ((hoCat.map (homSpaceMap (homSpaceMap G b c) g g')).obj k)
        ((hoCat.map (homSpaceMap (homSpaceMap G a c) d' t)).obj e)) := by
  have h := ((isPairSpan_projections hX).homSpace a b).homSpace f f'
  have := h.isEquivalence
  exact ⟨spanMapIso (spanCompIso h _)
    (spanCompIso (((isPairSpan_projections hX).homSpace a c).homSpace d t) _)
    (whiskerCompose (hX.tensor hX) τ τ' k e)
    (whiskerComposeMapIso (hX.tensor hX) hX τ τ' k e (fst X X))
    (whiskerComposeMapIso (hX.tensor hX) hX τ τ' k e (snd X X))
    (whiskerComposeMapIso (hX.tensor hX) hX τ τ' k e G)⟩

omit G in
/-- Whiskering by an arrow, then acting, whiskers by its identity, then composes. -/
theorem nonempty_moduleAction_iso {x y z : X.Obj} {a a' : (X.homSpace x y).Obj}
    {U : (X.homSpace y z).Obj} {p p' U' : (X.homSpace x z).Obj}
    (σ : (arrowSpan hX x y z).Point a U p) (σ' : (arrowSpan hX x y z).Point a' U p')
    (e : hoCat ((X.homSpace x z).homSpace p' U')) :
    Nonempty (moduleAction hX (isCompleteNFoldSegal_homSpace hX x z) σ σ' e ≅
      whiskerCompose hX σ σ' (hoCat.mk ((X.homSpace y z).idHom U)) e) := by
  obtain ⟨sw⟩ := (arrowSpan hX x y z).nonempty_comp_swap σ σ'
  exact ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft
      (Prod.sectR (hoCat.mk ((X.homSpace y z).idHom U)) _) sw ≪≫
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm :
      Prod.sectR (hoCat.mk ((X.homSpace y z).idHom U)) _ ⋙ CategoryTheory.Prod.swap _ _ ⋙
          (arrowSpan hX x y z).comp σ σ' ≅
        Prod.sectL _ (hoCat.mk ((X.homSpace y z).idHom U)) ⋙ (arrowSpan hX x y z).comp σ σ')) _⟩

/-- Equal whiskering arrows give isomorphic functors. -/
theorem nonempty_whiskerCompose_congr {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y z : X.Obj} {a a' : (X.homSpace x y).Obj}
    {b b' : (X.homSpace y z).Obj} {d d' c : (X.homSpace x z).Obj}
    (τ : (arrowSpan hX x y z).Point a b d) (τ' : (arrowSpan hX x y z).Point a' b' d')
    {k k' : hoCat ((X.homSpace y z).homSpace b b')} (h : k = k')
    (e : hoCat ((X.homSpace x z).homSpace d' c)) :
    Nonempty (whiskerCompose hX τ τ' k e ≅ whiskerCompose hX τ τ' k' e) :=
  ⟨eqToIso (congrArg (whiskerCompose hX τ τ' · e) h)⟩

/-- **Whiskering by an arrow, then acting, commutes with folding.** -/
theorem nonempty_pairedArrows_moduleAction
    (τ : (arrowSpan (hX.tensor hX) a b c).Point f g d)
    (τ' : (arrowSpan (hX.tensor hX) a b c).Point f' g d')
    (e : hoCat (((X ⊗ X).homSpace a c).homSpace d' t)) :
    Nonempty ((moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _)
          (pointImage (hX.tensor hX) hX (fst X X) τ) (pointImage (hX.tensor hX) hX (fst X X) τ')
          ((hoCat.map (homSpaceMap (homSpaceMap (fst X X) a c) d' t)).obj e)).prod
        (moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _)
          (pointImage (hX.tensor hX) hX (snd X X) τ) (pointImage (hX.tensor hX) hX (snd X X) τ')
          ((hoCat.map (homSpaceMap (homSpaceMap (snd X X) a c) d' t)).obj e)) ⋙
        pairedArrows hX G d t ≅
      pairedArrows hX G f f' ⋙ moduleAction hX (isCompleteNFoldSegal_homSpace hX _ _)
        (pointImage (hX.tensor hX) hX G τ) (pointImage (hX.tensor hX) hX G τ')
        ((hoCat.map (homSpaceMap (homSpaceMap G a c) d' t)).obj e)) := by
  have hk : ∀ F : X ⊗ X ⟶ X,
      (hoCat.map (homSpaceMap (homSpaceMap F b c) g g)).obj
          (hoCat.mk (((X ⊗ X).homSpace b c).idHom g)) =
        hoCat.mk ((X.homSpace (objMap F b) (objMap F c)).idHom (objMap (homSpaceMap F b c) g)) :=
    fun F => congrArg hoCat.mk (objMap_homSpaceMap_idHom (homSpaceMap F b c) g)
  obtain ⟨J⟩ := nonempty_pairedArrows_whiskerCompose hX G τ τ'
    (hoCat.mk (((X ⊗ X).homSpace b c).idHom g)) e
  obtain ⟨A₁⟩ := nonempty_moduleAction_iso hX (pointImage (hX.tensor hX) hX (fst X X) τ)
    (pointImage (hX.tensor hX) hX (fst X X) τ')
    ((hoCat.map (homSpaceMap (homSpaceMap (fst X X) a c) d' t)).obj e)
  obtain ⟨B₁⟩ := nonempty_whiskerCompose_congr hX (pointImage (hX.tensor hX) hX (fst X X) τ)
    (pointImage (hX.tensor hX) hX (fst X X) τ') (hk (fst X X)).symm
    ((hoCat.map (homSpaceMap (homSpaceMap (fst X X) a c) d' t)).obj e)
  obtain ⟨A₂⟩ := nonempty_moduleAction_iso hX (pointImage (hX.tensor hX) hX (snd X X) τ)
    (pointImage (hX.tensor hX) hX (snd X X) τ')
    ((hoCat.map (homSpaceMap (homSpaceMap (snd X X) a c) d' t)).obj e)
  obtain ⟨B₂⟩ := nonempty_whiskerCompose_congr hX (pointImage (hX.tensor hX) hX (snd X X) τ)
    (pointImage (hX.tensor hX) hX (snd X X) τ') (hk (snd X X)).symm
    ((hoCat.map (homSpaceMap (homSpaceMap (snd X X) a c) d' t)).obj e)
  obtain ⟨A₃⟩ := nonempty_moduleAction_iso hX (pointImage (hX.tensor hX) hX G τ)
    (pointImage (hX.tensor hX) hX G τ')
    ((hoCat.map (homSpaceMap (homSpaceMap G a c) d' t)).obj e)
  obtain ⟨B₃⟩ := nonempty_whiskerCompose_congr hX (pointImage (hX.tensor hX) hX G τ)
    (pointImage (hX.tensor hX) hX G τ') (hk G)
    ((hoCat.map (homSpaceMap (homSpaceMap G a c) d' t)).obj e)
  exact ⟨Functor.isoWhiskerRight (NatIso.prod (A₁ ≪≫ B₁) (A₂ ≪≫ B₂)) _ ≪≫ J ≪≫
    Functor.isoWhiskerLeft _ (B₃ ≪≫ A₃.symm)⟩

end Paired

end HigherFusion

end
