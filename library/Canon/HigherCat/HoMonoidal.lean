import Canon.HigherCat.HoCat
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.GammaDiagramMonoidal
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal homotopy category of a symmetric monoidal Segal space

A symmetric monoidal Segal space is a functor `A` out of Segal's category `Γ`. The homotopy
category of its underlying Segal space `A⟨1⟩` becomes a symmetric monoidal category: the tensor
product is the inverse of the Segal equivalence given by the two Segal morphisms of `⟨2⟩`,
followed by the fold map; the unit comes from `A⟨0⟩`, the associativity constraint from `A⟨3⟩`
and the symmetry from the exchange of the two elements of `⟨2⟩`. The pentagon is checked on
`A⟨4⟩`, so every law is proved here, for every symmetric monoidal Segal space. Such a structure
is unique up to a unique kind of isomorphism, a braided monoidal structure on the identity.

## Main definitions

* `HigherCat.InducedComparisons A`: the comparisons that exhibit a symmetric monoidal structure
  on the homotopy category of `A⟨1⟩` as the one read off the `Γ`-object `A`.
* `HigherCat.hoSymmMonoidal hA`: the symmetric monoidal structure on the homotopy category of a
  symmetric monoidal Segal space.

## Main results

* `HigherCat.exists_inducedComparisons`: the structure read off a symmetric monoidal Segal space
  exists.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))

/-- For morphisms `f`, `g` of `Γ` with composite `c`, the image of an object `T` under the
functor of homotopy categories induced by `c` is the image under the functor induced by `g` of
its image under the functor induced by `f`; the isomorphism is the identity of that object. -/
noncomputable def hoGammaCompIso {m m₁ m' : SegalGamma} (f : m ⟶ m₁) (g : m₁ ⟶ m')
    {c : m ⟶ m'} (h : f ≫ g = c) (T : hoCat (A.obj m)) :
    (hoCat.map (A.map c)).obj T ≅ (hoCat.map (A.map g)).obj ((hoCat.map (A.map f)).obj T) :=
  eqToIso (by
    subst h
    rw [A.map_comp]
    rfl)

/-- The image of an object under the functor of homotopy categories induced by an identity
morphism of `Γ` is that object; the isomorphism is its identity. -/
noncomputable def hoGammaIdIso {m : SegalGamma} (T : hoCat (A.obj m)) :
    (hoCat.map (A.map (𝟙 m))).obj T ≅ T :=
  eqToIso (by
    rw [A.map_id]
    rfl)

section

variable [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]

/-- The comparison of tensor products along a morphism `f` from `⟨m⟩` to `⟨2⟩` of `Γ`. Let `τ`
be a natural isomorphism, on the homotopy category of `A⟨2⟩`, from the tensor product of the
images under the two Segal morphisms to the image under the fold map. If `f` followed by the two
Segal morphisms is `a` and `b`, and `f` followed by the fold map is `c`, then for every object
`T` of the homotopy category of `A⟨m⟩` the component of `τ` at the image of `T` under `f` is an
isomorphism from the tensor product of the images of `T` under `a` and `b` to its image
under `c`. -/
noncomputable def tensorIsoAt
    (τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
        tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])))
    {m : SegalGamma} (f : m ⟶ (2 : ℕ)) {a b c : m ⟶ (1 : ℕ)}
    (ha : f ≫ SegalGamma.segalMorphism 2 0 = a) (hb : f ≫ SegalGamma.segalMorphism 2 1 = b)
    (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) (T : hoCat (A.obj m)) :
    (hoCat.map (A.map a)).obj T ⊗ (hoCat.map (A.map b)).obj T ≅ (hoCat.map (A.map c)).obj T :=
  (hoGammaCompIso A f _ ha T ⊗ᵢ hoGammaCompIso A f _ hb T) ≪≫
    τ.app ((hoCat.map (A.map f)).obj T) ≪≫ (hoGammaCompIso A f _ hc T).symm

end

/-- The comparisons that exhibit a given symmetric monoidal structure on the homotopy category
`h₁(A⟨1⟩)` as the one that a symmetric monoidal Segal space `A` induces. Write `f_*` for the
functor of homotopy categories induced by a morphism `f` of `Γ`. Besides the conditions on `A`, the
data are a natural isomorphism from the tensor product of the images under the two Segal morphisms
of `⟨2⟩` to the image under the fold, which makes the tensor product the functor of the span, and
one from the unit to the image of `A⟨0⟩`; they are such that the associator at the three images of
an object over `⟨3⟩`, the braiding at the two images of an object over `⟨2⟩` and the left unitor of
an object are the composites of these comparisons along the maps of `Γ` that fold, exchange and
include the elements. The right unitor is then the composite along the other inclusion, because
it is the braiding followed by the left unitor. Such comparisons exist for some structure
(`exists_inducedComparisons`), which is the assertion that the span gives a symmetric monoidal
structure.

The Segal maps of `A` are asked to be levelwise weak equivalences. If the values of `A` are
complete, this is the same as asking for Dwyer–Kan equivalences
(`isSymmetricMonoidal_iff_isSymmetricMonoidalSegal`). For other values the example of the source
also covers Segal maps that are only Dwyer–Kan equivalences. Then, too, a symmetric monoidal
structure with the same comparisons exists (`IsSymmetricMonoidalSegal.exists_comparisons`), it is
unique up to a braided monoidal structure on the identity functor
(`IsSymmetricMonoidalSegal.nonempty_braided_id`), and a map from `A` to a `Γ`-object with the
comparisons below, such as the completion of `A`, gives a braided monoidal functor
(`IsSymmetricMonoidalSegal.nonempty_braided_map`).

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the structure of Example 3.8 is determined up to isomorphism only, so being that structure is recorded by comparisons with the span, with A⟨0⟩ and with the maps of Γ; A may be a symmetric monoidal (n + 1)-fold Segal space, h₁ being taken in the first direction, and n = 0 is the source's case. -/
structure InducedComparisons [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] where
  /-- The functor out of `Γ` is a symmetric monoidal fold Segal space. -/
  isSymmetricMonoidal : IsSymmetricMonoidal A
  /-- The tensor product of the images under the two Segal morphisms is the fold. -/
  tensorIso : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
    tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))
  /-- The unit is the image of the value at `⟨0⟩`. -/
  unitIso : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
    hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))
  /-- The associator compares the two ways to fold an object over `⟨3⟩`. -/
  associator_eq : ∀ T : hoCat (A.obj (3 : ℕ)),
    (α_ ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 3 1))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T)).hom ≫
        ((hoCat.map (A.map (SegalGamma.segalMorphism 3 0))).obj T ◁
          (tensorIsoAt A tensorIso (SegalGamma.ofFun ![0, 1, 2])
            (a := SegalGamma.segalMorphism 3 1) (b := SegalGamma.segalMorphism 3 2)
            (c := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide))
            (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom) ≫
        (tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 2, 2])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.ofFun ![0, 1, 1])
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      ((tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 2, 0])
          (a := SegalGamma.segalMorphism 3 0) (b := SegalGamma.segalMorphism 3 1)
          (c := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom ▷
          (hoCat.map (A.map (SegalGamma.segalMorphism 3 2))).obj T) ≫
        (tensorIsoAt A tensorIso (SegalGamma.ofFun ![1, 1, 2])
          (a := SegalGamma.ofFun ![1, 1, 0]) (b := SegalGamma.segalMorphism 3 2)
          (c := SegalGamma.ofFun ![1, 1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom
  /-- The braiding comes from the exchange of the two elements of `⟨2⟩`. -/
  braiding_eq : ∀ T : hoCat (A.obj (2 : ℕ)),
    (β_ ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj T)
          ((hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj T)).hom ≫
        (tensorIsoAt A tensorIso (SegalGamma.ofFun ![2, 1])
          (a := SegalGamma.segalMorphism 2 1) (b := SegalGamma.segalMorphism 2 0)
          (c := SegalGamma.ofFun ![1, 1]) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide)) T).hom =
      tensorIso.hom.app T
  /-- The left unitor comes from the inclusion of `⟨1⟩` as the second element of `⟨2⟩`. -/
  leftUnitor_eq : ∀ X : hoCat (A.obj (1 : ℕ)),
    (λ_ X).hom =
      ((unitIso.hom.app ((hoCat.map (A.map (SegalGamma.ofFun (m' := 0) ![0]))).obj X) ≫
            (hoGammaCompIso A (SegalGamma.ofFun (m' := 0) ![0]) (SegalGamma.unitHom (1 : ℕ))
              rfl X).inv) ⊗ₘ (hoGammaIdIso A X).inv) ≫
        (tensorIsoAt A tensorIso (SegalGamma.ofFun ![2])
          (a := SegalGamma.ofFun (m' := 0) ![0] ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _)
          (c := 𝟙 _) (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
          (SegalGamma.hom_ext (by decide)) X).hom ≫
        (hoGammaIdIso A X).hom

/-- The diagram over `Γ` of the homotopy categories of the values of `A`. -/
noncomputable def hoDiagram : SegalGamma ⥤ Cat.{u, u} where
  obj m := Cat.of (hoCat (A.obj m))
  map f := (hoCat.map (A.map f)).toCatHom
  map_id m := by
    rw [A.map_id, hoCat.map_id]
    rfl
  map_comp f g := by
    rw [A.map_comp, hoCat.map_comp]
    rfl

variable {A}

/-- The theorem of Toën and Vezzosi quoted by the source: the homotopy category of a symmetric
monoidal Segal space has a symmetric monoidal structure whose tensor product is the inverse of
the Segal equivalence followed by the fold, with the unit from `⟨0⟩`, the associator from `⟨3⟩`
and the symmetry from the exchange. -/
theorem exists_inducedComparisons {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) :
    ∃ S : (m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))) ×
        @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m,
      Nonempty (@InducedComparisons 0 A S.1 S.2) := by
  have hP : SegalDiagram (hoDiagram A) := fun m => hA.isEquivalence_hoSegalFunctor m
  let M : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  let S : @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ M := hP.symmetricCategory
  let τ : (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
    tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) :=
    NatIso.ofComponents (fun T => hP.pairIso.app T) fun φ => hP.pairIso.hom.naturality φ
  have hu : SegalGamma.unitHom (1 : ℕ) = gammaFromZero := SegalGamma.hom_ext (by decide)
  let ε : (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) :=
    NatIso.ofComponents
      (fun T => (gammaPr (hoDiagram A) gammaFromZero).mapIso (hP.zeroIso _ T) ≪≫
        eqToIso (congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm))
      (fun {T T'} φ => by
        have e := Functor.congr_hom (congrArg (fun f => hoCat.map (A.map f)) hu) φ
        let G := hoCat.map (A.map gammaFromZero)
        let ζ := fun W : hoCat (A.obj (0 : ℕ)) => hP.zeroIso (hP.lift Fin.elim0) W
        have h₁ := congrArg (fun f => (hoCat.map (A.map f)).obj T) hu.symm
        have h₂ := congrArg (fun f => (hoCat.map (A.map f)).obj T') hu.symm
        change 𝟙 _ ≫ G.map (ζ T').hom ≫ eqToHom h₂ =
          (G.map (ζ T).hom ≫ eqToHom h₁) ≫ (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).map φ
        rw [e, Category.id_comp, show (ζ T').hom = (ζ T).hom ≫ φ from hP.zero_hom_ext _ _]
        simp [G]
        exact (congrArg (· ≫ eqToHom h₂) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  have key : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)) {X Y : hoCat (A.obj (1 : ℕ))}
      (jx : X ⟶ (hoCat.map (A.map a)).obj T) (jy : Y ⟶ (hoCat.map (A.map b)).obj T),
      (jx ⊗ₘ jy) ≫ (tensorIsoAt A τ f ha hb hc T).hom =
        hP.fold (W := T) ⟨f, ha, hb, hc⟩ jx jy := by
    intro k f a b c ha hb hc T X Y jx jy
    exact (hP.fold_eq (W := T) ⟨f, ha, hb, hc⟩ jx jy).symm
  have key₀ : ∀ {k : ℕ} (f : @Quiver.Hom SegalGamma _ k (2 : ℕ))
      {a b c : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
      (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
      (T : hoCat (A.obj k)),
      (tensorIsoAt A τ f ha hb hc T).hom =
        hP.fold (W := T) ⟨f, ha, hb, hc⟩ (𝟙 ((hoCat.map (A.map a)).obj T))
          (𝟙 ((hoCat.map (A.map b)).obj T)) := fun f _ _ _ ha hb hc T => by
    rw [← key, id_tensorHom_id, Category.id_comp]
  refine ⟨⟨M, S⟩, ⟨hA, τ, ε, fun T => ?_, fun T => ?_, fun X => ?_⟩⟩
  · rw [← id_tensorHom, ← tensorHom_id, key, key, key₀, key₀]
    exact hP.assocIso_fold (W := T) _ _ _ _ (𝟙 _) (𝟙 _) (𝟙 _)
  · have e : τ.hom.app T = (tensorIsoAt A τ (𝟙 _) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) T).hom := by
      have hT : (hoCat.map (A.map (𝟙 _))).obj T = T :=
        (congrArg (fun F : hoCat (A.obj (2 : ℕ)) ⥤ hoCat (A.obj (2 : ℕ)) => F.obj T)
          ((congrArg hoCat.map (A.map_id _)).trans (hoCat.map_id _)))
      rw [NatTrans.congr τ.hom hT.symm]
      simp [tensorIsoAt, hoGammaCompIso, eqToHom_map]
    rw [e, key₀, key₀]
    exact hP.braidIso_fold (W := T) _ _ _ _
  · let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    let jx : X ⟶ (hoCat.map (A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).obj X := (hoGammaIdIso A X).inv
    let z := f₀ ≫ SegalGamma.unitHom (1 : ℕ)
    have hz : z = gammaToZero 1 ≫ gammaFromZero := SegalGamma.hom_ext (by decide)
    have transport : ∀ {z : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)}
        (hz : z = gammaToZero 1 ≫ gammaFromZero)
        (s : GammaSplit z (@CategoryStruct.id SegalGamma _ (1 : ℕ)) (@CategoryStruct.id SegalGamma _ (1 : ℕ))),
        hP.fold (W := X) s ((hP.baseIso (m := 1) X).hom ≫ eqToHom
            (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm)) jx =
          (hP.leftIso X).hom ≫ jx := by
      intro z hz s
      subst hz
      exact (congrArg (fun t => hP.fold (W := X) s t jx) (Category.comp_id _)).trans
        (hP.leftIso_fold (m := 1) s (W := X) jx).symm
    rw [← Category.assoc, key]
    have hε : ε.hom.app ((hoCat.map (A.map f₀)).obj X) ≫
        (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        (hP.baseIso (m := 1) X).hom ≫ eqToHom
            (congrArg (fun g => (hoCat.map (A.map g)).obj X) hz.symm) := by
      have h₀ : (hoCat.map (A.map (gammaToZero 1))).obj X = (hoCat.map (A.map f₀)).obj X :=
        congrArg (fun g => (hoCat.map (A.map g)).obj X) (SegalGamma.hom_ext (by decide))
      rw [hP.baseIso_hom_of_eq (m := 1) X h₀.symm]
      simp only [ε, NatIso.ofComponents_hom_app, hoGammaCompIso, eqToIso.inv]
      have two : ∀ {a b c c' d : hoCat (A.obj (1 : ℕ))} (g : a ⟶ b) (p : b = c) (q : c = d)
          (p' : b = c') (q' : c' = d),
          (g ≫ eqToHom p) ≫ eqToHom q = (g ≫ eqToHom p') ≫ eqToHom q' := by
        intro a b c c' d g p q p' q'
        simp
      apply two
      exact congrArg (fun f => (hoCat.map (A.map f)).obj _) hu.symm
    rw [hε]
    exact (((((hP.leftIso X).hom ≫= (hoGammaIdIso A X).inv_hom_id).trans
      (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm).trans
      ((transport hz _).symm =≫ (hoGammaIdIso A X).hom))

/-- The symmetric monoidal structure on the homotopy category `h₁(A⟨1⟩)` of a symmetric monoidal
Segal space `A`: the span `A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` of the two Segal morphisms and the fold
gives the tensor product, `A⟨0⟩` the unit, `A⟨3⟩` the associator and the exchange of the two
elements of `⟨2⟩` the symmetry. The proof of existence builds it from the inverse of the Segal
equivalence; any two such structures are isomorphic by a braided monoidal structure on the
identity functor.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the source's structure depends on a quasi-inverse of the Segal equivalence and is fixed up to isomorphism only; one is chosen, any two being isomorphic by a braided monoidal identity functor; the unit constraints, which the source does not spell out, are the composites along the two inclusions of one element. -/
noncomputable def hoSymmMonoidal {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) :
    (m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))) ×
      @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ m :=
  Classical.choose (exists_inducedComparisons hA)

/-- The chosen structure is read off `A`. -/
theorem hoSymmMonoidal_nonempty_comparisons {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    (hA : IsSymmetricMonoidal A) :
    Nonempty (@InducedComparisons 0 A (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2) :=
  Classical.choose_spec (exists_inducedComparisons hA)

end HigherCat
