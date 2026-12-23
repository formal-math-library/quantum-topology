import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaOfFun

/-!
# Parts of a pointed set as morphisms of Segal's category

A part of the `m` elements of `⟨m⟩` other than the base point is a map to `⟨1⟩`, a pair of
disjoint parts a map to `⟨2⟩`; the three maps of `⟨2⟩` to `⟨1⟩` read off the parts and their
union.

## Main definitions

* `CobordismGeneral.GammaHom.ofPart S`, `CobordismGeneral.GammaHom.ofParts S T`.
-/

open CategoryTheory HigherCat

namespace CobordismGeneral

/-- The morphisms of Segal's category between two pointed sets given by numbers. -/
abbrev GammaHom (m k : ℕ) : Type := @Quiver.Hom SegalGamma _ m k

namespace GammaHom

variable {m : ℕ}

/-- The map to `⟨1⟩` with a given part as preimage of the element that is not the base point. -/
def ofPart (S : Finset (Fin m)) : GammaHom m 1 :=
  SegalGamma.ofFun fun i => if i ∈ S then 1 else 0

/-- The map to `⟨2⟩` with two given parts as preimages, the first where they overlap. -/
def ofParts (S T : Finset (Fin m)) : GammaHom m 2 :=
  SegalGamma.ofFun fun i => if i ∈ S then 1 else if i ∈ T then 2 else 0

/-- Morphisms out of `⟨m⟩` agree when they agree at the `m` elements. -/
theorem ext_succ {k : ℕ} {f g : GammaHom m k}
    (h : ∀ i : Fin m, f.hom.toFun i.succ = g.hom.toFun i.succ) : f = g :=
  SegalGamma.hom_ext (Fin.cases (f.hom.map_point.trans g.hom.map_point.symm) h)

/-- Every map to `⟨1⟩` is given by a part. -/
theorem exists_ofPart (s : GammaHom m 1) : ∃ S, s = ofPart S :=
  ⟨Finset.univ.filter fun i : Fin m => s.hom.toFun i.succ = 1, ext_succ fun i => by
    show s.hom.toFun i.succ = if i ∈ _ then (1 : Fin 2) else 0
    generalize hv : s.hom.toFun i.succ = v
    fin_cases v <;> simp [hv]⟩

/-- The first part of two. -/
theorem ofParts_comp_fst (S T : Finset (Fin m)) :
    ofParts S T ≫ SegalGamma.segalMorphism 2 0 = ofPart S :=
  ext_succ fun i => by
    show (SegalGamma.segalMorphism 2 0).hom.toFun
      (if i ∈ S then (1 : Fin 3) else if i ∈ T then 2 else 0) = if i ∈ S then (1 : Fin 2) else 0
    split_ifs <;> rfl

/-- The second part of two. -/
theorem ofParts_comp_snd {S T : Finset (Fin m)} (h : Disjoint S T) :
    ofParts S T ≫ SegalGamma.segalMorphism 2 1 = ofPart T :=
  ext_succ fun i => by
    show (SegalGamma.segalMorphism 2 1).hom.toFun
      (if i ∈ S then (1 : Fin 3) else if i ∈ T then 2 else 0) = if i ∈ T then (1 : Fin 2) else 0
    split_ifs with hS hT <;> first | rfl | exact absurd hT (Finset.disjoint_left.1 h hS)

/-- The union of two parts. -/
theorem ofParts_comp_fold (S T : Finset (Fin m)) :
    ofParts S T ≫ SegalGamma.fold = ofPart (S ∪ T) :=
  ext_succ fun i => by
    show SegalGamma.fold.hom.toFun (if i ∈ S then (1 : Fin 3) else if i ∈ T then 2 else 0) =
      if i ∈ S ∪ T then (1 : Fin 2) else 0
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] <;> rfl

/-- A Segal morphism is the map of a one-element part. -/
theorem segalMorphism_eq_ofPart (i : Fin m) : SegalGamma.segalMorphism m i = ofPart {i} :=
  ext_succ fun j => by
    show (if (j.succ : ℕ) = i.succ.val then (1 : Fin 2) else 0) =
      if j ∈ ({i} : Finset _) then 1 else 0
    simp [Fin.val_inj]

end GammaHom

end CobordismGeneral
