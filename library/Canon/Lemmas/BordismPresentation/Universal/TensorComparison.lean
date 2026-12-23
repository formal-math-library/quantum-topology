/-
The tensor and unit comparisons of the pseudofunctor given by a model, with its four cells.
-/
import Canon.Lemmas.BordismPresentation.Universal.EqualComparison
import Canon.Lemmas.BordismPresentation.Universal.Pseudofunctor

/-!
# The comparisons of the pseudofunctor of a model

The pseudofunctor `Z : F → N` given by a model takes tensor products of objects, 1-morphisms and
2-morphisms, and the comparison cells of the tensor product, to those of `N`. So the tensor
comparison `χ` and the unit comparison `ι` have identities as components, and the cells `ω`,
`γ`, `δ`, `u` are the unit cells of the identity homomorphism of `N` at the values.

* `BordismPresentation.Universal.Coordinates.tensorComparison`,
  `BordismPresentation.Universal.Coordinates.unitComparison`: `χ` and `ι`.
* `BordismPresentation.Universal.Coordinates.omegaLift`, `gammaLift`, `deltaLift`, `braidLift`:
  the four cells, at lifts.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Universal

/-- The adjoint equivalence given by an equality of objects. -/
def equivalenceOfEq {B : Type*} [Bicategory B] :
    {X Y : B} → X = Y → Bicategory.Equivalence X Y
  | X, _, rfl => Bicategory.Equivalence.id X

namespace Coordinates

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  {c : Coordinates P F} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- The value of the word of a tensor product is the tensor product of the values. -/
theorem word_tensorLift {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (l : c.ObjLift (F.monoidal.tensorObj x y)) :
    N.monoidal.tensorObj (φ.word lx.1) (φ.word ly.1) = φ.word l.1 := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : l = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The value of the word of the unit object is the unit object. -/
theorem word_unitLift (l : c.ObjLift F.monoidal.tensorUnit.unit) :
    N.monoidal.tensorUnit.unit = φ.word l.1 := by
  obtain rfl : l = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The value of the sentence of a tensor product is the tensor product of the values. -/
theorem sentence_tensorLift {x x' y y' : F.carrier} {lx : c.ObjLift x} {lx' : c.ObjLift x'}
    {ly : c.ObjLift y} {ly' : c.ObjLift y'} {l : c.ObjLift (F.monoidal.tensorObj x y)}
    {l' : c.ObjLift (F.monoidal.tensorObj x' y')} {f : x ⟶ x'} {g : y ⟶ y'}
    (lf : c.HomLift lx lx' f) (lg : c.HomLift ly ly' g)
    (lfg : c.HomLift l l' (F.monoidal.tensorHom f g)) :
    HEq (N.monoidal.tensorHom (φ.sentence lf.1) (φ.sentence lg.1)) (φ.sentence lfg.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨a', rfl⟩ := lx'
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨b', rfl⟩ := ly'
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain rfl : l = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a'.tensor b', rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lfg = ⟨r.tensor s, HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The value of a tensor product of 2-morphisms is the tensor product of the values. -/
theorem liftValue_tensor {x x' y y' : F.carrier} {lx : c.ObjLift x} {lx' : c.ObjLift x'}
    {ly : c.ObjLift y} {ly' : c.ObjLift y'} {l : c.ObjLift (F.monoidal.tensorObj x y)}
    {l' : c.ObjLift (F.monoidal.tensorObj x' y')} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (lf : c.HomLift lx lx' f) (lf' : c.HomLift lx lx' f') (lg : c.HomLift ly ly' g)
    (lg' : c.HomLift ly ly' g') (lfg : c.HomLift l l' (F.monoidal.tensorHom f g))
    (lfg' : c.HomLift l l' (F.monoidal.tensorHom f' g')) (η : f ⟶ f') (θ : g ⟶ g') :
    HEq (tensorMap₂ N.monoidal.tensor (c.liftValue φ lf lf' η) (c.liftValue φ lg lg' θ))
      (c.liftValue φ lfg lfg' (tensorMap₂ F.monoidal.tensor η θ)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨a', rfl⟩ := lx'
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨b', rfl⟩ := ly'
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨r', ⟨⟩⟩ := lf'
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨s', ⟨⟩⟩ := lg'
  obtain rfl : l = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a'.tensor b', rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lfg = ⟨r.tensor s, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lfg' = ⟨r'.tensor s', HEq.rfl⟩ := Subsingleton.elim _ _
  exact heq_of_eq
    ((c.corresponds_value φ η).tensor (c.corresponds_value φ θ)).value_eq.symm

/-- The comparisons of the tensor products with identities have equal values. -/
theorem liftValue_tensorId {x y : F.carrier} {lx : c.ObjLift x} {ly : c.ObjLift y}
    {l : c.ObjLift (F.monoidal.tensorObj x y)} (li : c.HomLift lx lx (𝟙 x))
    (lj : c.HomLift ly ly (𝟙 y)) (lij : c.HomLift l l (F.monoidal.tensorHom (𝟙 x) (𝟙 y)))
    (lid : c.HomLift l l (𝟙 (F.monoidal.tensorObj x y))) :
    HEq (tensorMap₂ N.monoidal.tensor (eqToHom (c.sentence_idLift φ lx li))
          (eqToHom (c.sentence_idLift φ ly lj)) ≫
        (N.monoidal.tensorIdIso (φ.word lx.1) (φ.word ly.1)).hom)
      (c.liftValue φ lij lid (F.monoidal.tensorIdIso x y).hom ≫
        eqToHom (c.sentence_idLift φ l lid)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : l = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : li = ⟨idSentence a, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lj = ⟨idSentence b, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lij = ⟨(idSentence a).tensor (idSentence b), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lid = ⟨idSentence (a.tensor b), HEq.rfl⟩ := Subsingleton.elim _ _
  refine heq_of_eq (((congrArg (· ≫ _) (tensorMap₂_eq_id N.monoidal.tensor rfl rfl)).trans
    (Category.id_comp _)).trans ?_)
  exact ((c.correspondsIso_tensorIdIso φ a b).1.value_eq.symm).trans (Category.comp_id _).symm

/-- The comparisons of the tensor products with composites have equal values. -/
theorem liftValue_tensorComp {x y z x' y' z' : F.carrier} {lx : c.ObjLift x}
    {ly : c.ObjLift y} {lz : c.ObjLift z} {lx' : c.ObjLift x'} {ly' : c.ObjLift y'}
    {lz' : c.ObjLift z'} {lxx : c.ObjLift (F.monoidal.tensorObj x x')}
    {lyy : c.ObjLift (F.monoidal.tensorObj y y')} {lzz : c.ObjLift (F.monoidal.tensorObj z z')}
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (lf : c.HomLift lx ly f) (lg : c.HomLift ly lz g) (lf' : c.HomLift lx' ly' f')
    (lg' : c.HomLift ly' lz' g') (lfg : c.HomLift lx lz (f ≫ g))
    (lfg' : c.HomLift lx' lz' (f' ≫ g'))
    (lff : c.HomLift lxx lyy (F.monoidal.tensorHom f f'))
    (lgg : c.HomLift lyy lzz (F.monoidal.tensorHom g g'))
    (lt : c.HomLift lxx lzz (F.monoidal.tensorHom (f ≫ g) (f' ≫ g')))
    (lc : c.HomLift lxx lzz (F.monoidal.tensorHom f f' ≫ F.monoidal.tensorHom g g')) :
    HEq (tensorMap₂ N.monoidal.tensor (eqToHom (c.sentence_compLift φ lf lg lfg))
          (eqToHom (c.sentence_compLift φ lf' lg' lfg')) ≫
        (tensorator N.monoidal.tensor (φ.sentence lf.1) (φ.sentence lg.1) (φ.sentence lf'.1)
          (φ.sentence lg'.1)).inv)
      (c.liftValue φ lt lc (tensorator F.monoidal.tensor f g f' g').inv ≫
        eqToHom (c.sentence_compLift φ lff lgg lc)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain ⟨a', rfl⟩ := lx'
  obtain ⟨b', rfl⟩ := ly'
  obtain ⟨d', rfl⟩ := lz'
  obtain ⟨r, ⟨⟩⟩ := lf
  obtain ⟨s, ⟨⟩⟩ := lg
  obtain ⟨r', ⟨⟩⟩ := lf'
  obtain ⟨s', ⟨⟩⟩ := lg'
  obtain rfl : lxx = ⟨a.tensor a', rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyy = ⟨b.tensor b', rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lzz = ⟨d.tensor d', rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lfg = ⟨s.comp r, HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lfg' = ⟨s'.comp r', HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lff = ⟨r.tensor r', HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lgg = ⟨s.tensor s', HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lt = ⟨(s.comp r).tensor (s'.comp r'), HEq.rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lc = ⟨(s.tensor s').comp (r.tensor r'), HEq.rfl⟩ := Subsingleton.elim _ _
  refine heq_of_eq (((congrArg (· ≫ _) (tensorMap₂_eq_id N.monoidal.tensor rfl rfl)).trans
    (Category.id_comp _)).trans ?_)
  exact ((c.correspondsIso_tensorator φ r s r' s').2.value_eq.symm).trans
    (Category.comp_id _).symm

variable (c φ)

/-- The tensor comparison `χ` of the pseudofunctor given by a model: identities as components. -/
def tensorComparison :
    Bicategory.Equivalence (((c.pseudofunctor φ).prod (c.pseudofunctor φ)).comp N.monoidal.tensor)
      (F.monoidal.tensor.comp (c.pseudofunctor φ)) :=
  comparisonOfEq (fun X => word_tensorLift (c.objLift X.1) (c.objLift X.2) _)
    (fun f => sentence_tensorLift (c.homLift _ _ f.1) (c.homLift _ _ f.2) _)
    (fun η => liftValue_tensor (c.homLift _ _ _) (c.homLift _ _ _) (c.homLift _ _ _)
      (c.homLift _ _ _) _ _ η.1 η.2)
    (fun _ => liftValue_tensorId (c.homLift _ _ _) (c.homLift _ _ _) _ _)
    (fun f g => liftValue_tensorComp (c.homLift _ _ f.1) (c.homLift _ _ g.1) (c.homLift _ _ f.2)
      (c.homLift _ _ g.2) (c.homLift _ _ _) (c.homLift _ _ _) (c.homLift _ _ _) (c.homLift _ _ _)
      _ _)

/-- The unit comparison `ι` of the pseudofunctor given by a model: an identity. -/
def unitComparison :
    Bicategory.Equivalence N.monoidal.tensorUnit.unit
      ((c.pseudofunctor φ).obj F.monoidal.tensorUnit.unit) :=
  equivalenceOfEq (word_unitLift _)

section Cells

variable {c φ}

/-- The associativity cell `ω` at lifts: that of the identity homomorphism at the values. -/
def omegaLift {x y z : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y) (lz : c.ObjLift z)
    (lxy : c.ObjLift (F.monoidal.tensorObj x y)) (lyz : c.ObjLift (F.monoidal.tensorObj y z))
    (l : c.ObjLift (F.monoidal.tensorObj (F.monoidal.tensorObj x y) z))
    (l' : c.ObjLift (F.monoidal.tensorObj x (F.monoidal.tensorObj y z)))
    (la : c.HomLift l l' (F.monoidal.assocApp x y z)) :
    N.monoidal.tensorHom (eqToHom (word_tensorLift lx ly lxy)) (𝟙 (φ.word lz.1)) ≫
        eqToHom (word_tensorLift lxy lz l) ≫ φ.sentence la.1 ≅
      N.monoidal.assocApp (φ.word lx.1) (φ.word ly.1) (φ.word lz.1) ≫
        N.monoidal.tensorHom (𝟙 (φ.word lx.1)) (eqToHom (word_tensorLift ly lz lyz)) ≫
          eqToHom (word_tensorLift lx lyz l') := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyz = ⟨b.tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨(a.tensor b).tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a.tensor (b.tensor d), rfl⟩ := Subsingleton.elim _ _
  obtain rfl : la = ⟨symSentence (.assoc a b d), HEq.rfl⟩ := Subsingleton.elim _ _
  exact SymBicatId.omega (φ.word a) (φ.word b) (φ.word d)

/-- The left unit cell `γ` at lifts: that of the identity homomorphism at the values. -/
def gammaLift {x : F.carrier} (lu : c.ObjLift F.monoidal.tensorUnit.unit) (lx : c.ObjLift x)
    (l : c.ObjLift (F.monoidal.tensorObj F.monoidal.tensorUnit.unit x))
    (ll : c.HomLift l lx (F.monoidal.tensorUnit.lApp x)) :
    N.monoidal.tensorUnit.lApp (φ.word lx.1) ≅
      N.monoidal.tensorHom (equivalenceOfEq (word_unitLift (φ := φ) lu)).hom (𝟙 (φ.word lx.1)) ≫
        eqToHom (word_tensorLift lu lx l) ≫ φ.sentence ll.1 := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨FreeMonoidalCategory.tensor .unit a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : ll = ⟨symSentence (.leftUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact SymBicatId.gamma (φ.word a)

/-- The right unit cell `δ` at lifts: that of the identity homomorphism at the values. -/
def deltaLift {x : F.carrier} (lu : c.ObjLift F.monoidal.tensorUnit.unit) (lx : c.ObjLift x)
    (l : c.ObjLift (F.monoidal.tensorObj x F.monoidal.tensorUnit.unit))
    (lr : c.HomLift l lx (F.monoidal.tensorUnit.rApp x)) :
    N.monoidal.tensorHom (𝟙 (φ.word lx.1)) (equivalenceOfEq (word_unitLift (φ := φ) lu)).hom ≫
        eqToHom (word_tensorLift lx lu l) ≫ φ.sentence lr.1 ≅
      N.monoidal.tensorUnit.rApp (φ.word lx.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨a.tensor .unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lr = ⟨invSentence (.rightUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  exact SymBicatId.delta (φ.word a)

/-- The braiding cell `u` at lifts: the unitor square of the braiding at the values. -/
def braidLift {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lxy : c.ObjLift (F.monoidal.tensorObj x y)) (lyx : c.ObjLift (F.monoidal.tensorObj y x))
    (lb : c.HomLift lxy lyx (F.sylleptic.braiding.bApp x y)) :
    N.sylleptic.braiding.bApp (φ.word lx.1) (φ.word ly.1) ≫
        eqToHom (word_tensorLift ly lx lyx) ≅
      eqToHom (word_tensorLift lx ly lxy) ≫ φ.sentence lb.1 := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyx = ⟨b.tensor a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lb = ⟨symSentence (.braid a b), HEq.rfl⟩ := Subsingleton.elim _ _
  exact idNat (N.sylleptic.braiding.bApp (φ.word a) (φ.word b))

end Cells

end Coordinates

end BordismPresentation.Universal
