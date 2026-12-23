/-
The structure cells of a free symmetric monoidal bicategory correspond to those of a model.
-/
import Canon.Lemmas.BordismPresentation.Universal.Coordinates

/-!
# Structure cells under the coordinates of a free bicategory

For coordinates `c` of a bicategory `F` free on a presentation and a model `φ` in `N`, each
structure 2-cell of `F` between the values of words corresponds to the structure 2-cell of `N` of
the same name: the constraints of the bicategory, the tensorator, the naturality cells of the
associator, of both unitors and of the braiding, the pentagonator, the two hexagonators and the
full twist. The naturality cell of the right unitor, which Table 2.5 records by a mate, is recovered
from its symbol.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal.Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  (c : Coordinates P F) {N : SymMonBicat.{w, v, u₁}} (φ : P.Model N)

/-- The identity sentence at a word. -/
abbrev idSentence (a : FreeMonoidalCategory P.gen₀) : BinarySentence P.gen₁ a a :=
  .word (.sym (.id a))

/-- The sentence of a structure symbol. -/
abbrev symSentence {a b : FreeMonoidalCategory P.gen₀} (x : BinaryWord₁.Symbol P.gen₀ a b) :
    BinarySentence P.gen₁ a b :=
  .word (.sym x)

/-- The sentence of the formal inverse of a structure symbol. -/
abbrev invSentence {a b : FreeMonoidalCategory P.gen₀} (x : BinaryWord₁.Symbol P.gen₀ a b) :
    BinarySentence P.gen₁ b a :=
  .word (.symInv x)

variable {a b d e a' b' d' : FreeMonoidalCategory P.gen₀}

section Bicategory

/-- The associators correspond. -/
theorem correspondsIso_associator (f : BinarySentence P.gen₁ a b) (g : BinarySentence P.gen₁ b d)
    (h : BinarySentence P.gen₁ d e) :
    c.CorrespondsIso φ (f := h.comp (g.comp f)) (g := (h.comp g).comp f)
      (α_ (c.sentence f) (c.sentence g) (c.sentence h))
      (α_ (φ.sentence f) (φ.sentence g) (φ.sentence h)) :=
  (c.correspondsIso_sym φ (.assocComp h g f)).symm

/-- The left unitors correspond. -/
theorem correspondsIso_leftUnitor (f : BinarySentence P.gen₁ a b) :
    c.CorrespondsIso φ (f := f.comp (idSentence a)) (g := f)
      (λ_ (c.sentence f)) (λ_ (φ.sentence f)) :=
  c.correspondsIso_sym φ (.rightUnitComp f)

/-- The right unitors correspond. -/
theorem correspondsIso_rightUnitor (f : BinarySentence P.gen₁ a b) :
    c.CorrespondsIso φ (f := (idSentence b).comp f) (g := f)
      (ρ_ (c.sentence f)) (ρ_ (φ.sentence f)) :=
  c.correspondsIso_sym φ (.leftUnitComp f)

variable {c φ}

/-- The mates of corresponding squares correspond. -/
theorem CorrespondsIso.mateNatIso {u : BinarySentence P.gen₁ a a'}
    {u' : BinarySentence P.gen₁ a' a} {v : BinarySentence P.gen₁ b b'}
    {v' : BinarySentence P.gen₁ b' b} {p : BinarySentence P.gen₁ a b}
    {q : BinarySentence P.gen₁ a' b'} {ε : c.sentence u' ≫ c.sentence u ≅ 𝟙 (c.word a')}
    {ε' : φ.sentence u' ≫ φ.sentence u ≅ 𝟙 (φ.word a')}
    {η : 𝟙 (c.word b) ≅ c.sentence v ≫ c.sentence v'}
    {η' : 𝟙 (φ.word b) ≅ φ.sentence v ≫ φ.sentence v'}
    {n : c.sentence p ≫ c.sentence v ≅ c.sentence u ≫ c.sentence q}
    {n' : φ.sentence p ≫ φ.sentence v ≅ φ.sentence u ≫ φ.sentence q}
    (hε : c.CorrespondsIso φ (f := u.comp u') (g := idSentence a') ε ε')
    (hη : c.CorrespondsIso φ (f := idSentence b) (g := v'.comp v) η η')
    (hn : c.CorrespondsIso φ (f := v.comp p) (g := q.comp u) n n') :
    c.CorrespondsIso φ (f := v'.comp q) (g := p.comp u')
      (CategoryTheory.Bicategory.mateNatIso ε η n)
      (CategoryTheory.Bicategory.mateNatIso ε' η' n') :=
  (c.correspondsIso_leftUnitor φ (v'.comp q)).symm.trans
    ((hε.symm.whiskerRight (v'.comp q)).trans
      ((c.correspondsIso_associator φ u' u (v'.comp q)).trans
        (CorrespondsIso.whiskerLeft u'
          ((c.correspondsIso_associator φ u q v').symm.trans
            ((hn.symm.whiskerRight v').trans
              ((c.correspondsIso_associator φ p v v').trans
                ((hη.symm.whiskerLeft p).trans (c.correspondsIso_rightUnitor φ p))))))))

end Bicategory

section Tensor

/-- The tensorators correspond. -/
theorem correspondsIso_tensorator (f : BinarySentence P.gen₁ a b) (f' : BinarySentence P.gen₁ b d)
    (g : BinarySentence P.gen₁ a' b') (g' : BinarySentence P.gen₁ b' d') :
    c.CorrespondsIso φ (f := (f'.tensor g').comp (f.tensor g))
      (g := (f'.comp f).tensor (g'.comp g))
      (tensorator F.monoidal.tensor (c.sentence f) (c.sentence f') (c.sentence g) (c.sentence g'))
      (tensorator N.monoidal.tensor (φ.sentence f) (φ.sentence f') (φ.sentence g)
        (φ.sentence g')) :=
  c.correspondsIso_sym φ (.tensorator f' g' f g)

/-- The comparisons `𝟙 ⊗ 𝟙 ≅ 𝟙` correspond. -/
theorem correspondsIso_tensorIdIso (a b : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ (f := (idSentence a).tensor (idSentence b))
      (g := idSentence (a.tensor b))
      (F.monoidal.tensorIdIso (c.word a) (c.word b))
      (N.monoidal.tensorIdIso (φ.word a) (φ.word b)) :=
  (c.correspondsIso_sym φ (.tensorUnit a b)).symm

variable {c φ}

end Tensor

section Naturality

/-- The naturality cells of the associators correspond. -/
theorem correspondsIso_assocNat (f : BinarySentence P.gen₁ a a')
    (g : BinarySentence P.gen₁ b b') (h : BinarySentence P.gen₁ d d') :
    c.CorrespondsIso φ
      (f := (symSentence (.assoc a' b' d')).comp ((f.tensor g).tensor h))
      (g := (f.tensor (g.tensor h)).comp (symSentence (.assoc a b d)))
      (F.monoidal.assocNat (c.sentence f) (c.sentence g) (c.sentence h))
      (N.monoidal.assocNat (φ.sentence f) (φ.sentence g) (φ.sentence h)) :=
  (c.correspondsIso_sym φ (.assocNat f g h)).symm

/-- The naturality cells of the left unitors correspond. -/
theorem correspondsIso_lNat (f : BinarySentence P.gen₁ a b) :
    c.CorrespondsIso φ
      (f := (symSentence (.leftUnitor b)).comp ((idSentence .unit).tensor f))
      (g := f.comp (symSentence (.leftUnitor a)))
      (F.monoidal.tensorUnit.lNat (c.sentence f))
      (N.monoidal.tensorUnit.lNat (φ.sentence f)) :=
  (c.correspondsIso_sym φ (.leftUnitNat f)).symm

/-- The units of the right unitors correspond. -/
theorem correspondsIso_rightUnitorUnit (a : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ (f := idSentence (a.tensor .unit))
      (g := (symSentence (.rightUnitor a)).comp (invSentence (.rightUnitor a)))
      (F.monoidal.tensorUnit.rightUnitor.unitAppIso (c.word a))
      (N.monoidal.tensorUnit.rightUnitor.unitAppIso (φ.word a)) :=
  (c.correspondsIso_sym φ (.counit (.rightUnitor a))).symm

/-- The counits of the right unitors correspond. -/
theorem correspondsIso_rightUnitorCounit (a : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ
      (f := (invSentence (.rightUnitor a)).comp (symSentence (.rightUnitor a)))
      (g := idSentence a)
      (F.monoidal.tensorUnit.rightUnitor.counitAppIso (c.word a))
      (N.monoidal.tensorUnit.rightUnitor.counitAppIso (φ.word a)) :=
  (c.correspondsIso_sym φ (.unit (.rightUnitor a))).symm

/-- The naturality cells of the right unitors `A ⊗ 1 → A` correspond. -/
theorem correspondsIso_rNat (f : BinarySentence P.gen₁ a b) :
    c.CorrespondsIso φ
      (f := (invSentence (.rightUnitor b)).comp (f.tensor (idSentence .unit)))
      (g := f.comp (invSentence (.rightUnitor a)))
      (F.monoidal.tensorUnit.rNat (c.sentence f))
      (N.monoidal.tensorUnit.rNat (φ.sentence f)) := by
  have h := ((c.correspondsIso_rightUnitorUnit φ a).symm).mateNatIso
    (c.correspondsIso_rightUnitorCounit φ b).symm
    (c.correspondsIso_sym φ (.rightUnitNat f)).symm
  exact (congrArg₂ (c.CorrespondsIso φ)
    (F.monoidal.tensorUnit.rightUnitor.hom_naturality_eq_mateNatIso (c.sentence f))
    (N.monoidal.tensorUnit.rightUnitor.hom_naturality_eq_mateNatIso (φ.sentence f))).mpr h

/-- The naturality cells of the braidings correspond. -/
theorem correspondsIso_bNat (f : BinarySentence P.gen₁ a a') (g : BinarySentence P.gen₁ b b') :
    c.CorrespondsIso φ
      (f := (symSentence (.braid a' b')).comp (f.tensor g))
      (g := (g.tensor f).comp (symSentence (.braid a b)))
      (F.symmetric.braiding.bNat (c.sentence f) (c.sentence g))
      (N.symmetric.braiding.bNat (φ.sentence f) (φ.sentence g)) :=
  (c.correspondsIso_sym φ (.braidNat f g)).symm

end Naturality

section TwoCells

/-- The pentagonators correspond. -/
theorem correspondsIso_pentagonator (a b d e : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ
      (f := (((idSentence a).tensor (symSentence (.assoc b d e))).comp
        (symSentence (.assoc a (b.tensor d) e))).comp
          ((symSentence (.assoc a b d)).tensor (idSentence e)))
      (g := (symSentence (.assoc a b (d.tensor e))).comp (symSentence (.assoc (a.tensor b) d e)))
      (F.monoidal.pentagonator.app (c.word a) (c.word b) (c.word d) (c.word e))
      (N.monoidal.pentagonator.app (φ.word a) (φ.word b) (φ.word d) (φ.word e)) :=
  c.correspondsIso_sym φ (.pentagonator a b d e)

/-- The hexagonators `R` correspond. -/
theorem correspondsIso_hexR (a b d : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ
      (f := ((symSentence (.assoc b d a)).comp (symSentence (.braid a (b.tensor d)))).comp
        (symSentence (.assoc a b d)))
      (g := (((idSentence b).tensor (symSentence (.braid a d))).comp
        (symSentence (.assoc b a d))).comp ((symSentence (.braid a b)).tensor (idSentence d)))
      (F.symmetric.hexagonators.hexR (c.word a) (c.word b) (c.word d))
      (N.symmetric.hexagonators.hexR (φ.word a) (φ.word b) (φ.word d)) :=
  c.correspondsIso_sym φ (.hexR a b d)

/-- The hexagonators `S` correspond. -/
theorem correspondsIso_hexS (a b d : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ
      (f := ((invSentence (.assoc d a b)).comp (symSentence (.braid (a.tensor b) d))).comp
        (invSentence (.assoc a b d)))
      (g := (((symSentence (.braid a d)).tensor (idSentence b)).comp
        (invSentence (.assoc a d b))).comp ((idSentence a).tensor (symSentence (.braid b d))))
      (F.symmetric.hexagonators.hexS (c.word a) (c.word b) (c.word d))
      (N.symmetric.hexagonators.hexS (φ.word a) (φ.word b) (φ.word d)) :=
  c.correspondsIso_sym φ (.hexS a b d)

/-- The full twists correspond. -/
theorem correspondsIso_fullTwistIso (a b : FreeMonoidalCategory P.gen₀) :
    c.CorrespondsIso φ
      (f := (symSentence (.braid b a)).comp (symSentence (.braid a b)))
      (g := idSentence (a.tensor b))
      (F.symmetric.syllepsis.fullTwistIso (c.word a) (c.word b))
      (N.symmetric.syllepsis.fullTwistIso (φ.word a) (φ.word b)) :=
  (c.correspondsIso_sym φ (.syllepsis a b)).symm

end TwoCells

end BordismPresentation.Universal.Coordinates
