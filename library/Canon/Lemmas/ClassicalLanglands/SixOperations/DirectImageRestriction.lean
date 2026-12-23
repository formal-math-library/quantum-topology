import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction

/-!
# Direct image is local on the target

Let `f : X ⟶ Y` be a continuous map, `φ : S ⟶ f_* R` a map of sheaves of rings and `V` an open of
`Y` with preimage `U`. Then `f` restricts to `U ⟶ V`, `φ` to a map of the restricted sheaves of
rings, and the restriction to `V` of a direct image of modules is the direct image of the
restriction to `U`.

## Main definitions

* `ClassicalLanglands.preimageRestrictMap`: the restriction `U ⟶ V` of `f`.
* `ClassicalLanglands.preimageRestrictRingMap`: the restriction of `φ`.
* `ClassicalLanglands.pushforwardRestrictModulesIso`: the comparison.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)

/-- The restriction of `f` to the preimage of an open `V`, as a map to `V`. -/
def preimageRestrictMap :
    (Opens.toTopCat X).obj ((Opens.map f).obj V) ⟶ (Opens.toTopCat Y).obj V :=
  TopCat.ofHom ⟨fun x => ⟨f x.1, x.2⟩, by fun_prop⟩

/-- The preimage in `X` of an open of `V` is the image of its preimage in `f⁻¹V`. -/
def preimageRestrictOpensIso :
    Opens.map (preimageRestrictMap f V) ⋙ openImage ((Opens.map f).obj V) ≅
      openImage V ⋙ Opens.map f :=
  NatIso.ofComponents (fun W => eqToIso (by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyW, rfl⟩
      exact ⟨⟨f y, hy⟩, hyW, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyW, e⟩
      have hx : f x ∈ V := by
        rw [show f x = y from e.symm]
        exact hy
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : (⟨f x, hx⟩ : (Opens.toTopCat Y).obj V) = ⟨y, hy⟩ := Subtype.ext e.symm
      change (⟨f x, hx⟩ : (Opens.toTopCat Y).obj V) ∈ W
      rw [this]
      exact hyW)) fun _ => Subsingleton.elim _ _

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

/-- The restriction of a map of sheaves of rings `S ⟶ f_* R` over an open of the target. -/
def preimageRestrictRingMap :
    restrictSheafRing V S ⟶
      ((Opens.map (preimageRestrictMap f V)).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
        (Opens.grothendieckTopology ((Opens.toTopCat X).obj ((Opens.map f).obj V)))).obj
        (restrictSheafRing ((Opens.map f).obj V) R) :=
  ⟨Functor.whiskerLeft (openImage V).op φ.hom ≫
    Functor.whiskerRight (NatTrans.op (preimageRestrictOpensIso f V).hom) R.obj⟩

/-- **Direct image commutes with restriction to an open of the target.** -/
def pushforwardRestrictModulesIso :
    SheafOfModules.pushforward.{u} φ ⋙ restrictModules V S ≅
      restrictModules ((Opens.map f).obj V) R ⋙
        SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ) :=
  letI := Functor.isContinuous_comp (openImage V) (Opens.map f)
    (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V)) (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)
  letI := Functor.isContinuous_comp (Opens.map (preimageRestrictMap f V))
    (openImage ((Opens.map f).obj V))
    (Opens.grothendieckTopology ((Opens.toTopCat Y).obj V))
    (Opens.grothendieckTopology ((Opens.toTopCat X).obj ((Opens.map f).obj V)))
    (Opens.grothendieckTopology X)
  SheafOfModules.pushforwardComp _ _ ≪≫
    SheafOfModules.pushforwardCongr₂ _ (preimageRestrictOpensIso f V) (by
      ext W : 3
      rfl) ≪≫ (SheafOfModules.pushforwardComp _ _).symm

end ClassicalLanglands
