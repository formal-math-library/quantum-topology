/-
A surface beside a disc stands for pairs, in the reading of an action.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachData
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachReading
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.GeneratorCells
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Indices
import Canon.Lemmas.PrOperad.Tensor

/-!
# The surface beside a disc, read

When a map on surfaces over pointed finite sets sends the attachment of discs along a collar to an
action, the value at the surface is the module, the value beside a disc is made of the pairs, and
keeping the surface, keeping the disc and attaching are the two projections and the action.

## Main definitions

* `FactorizationHomology.Bridge.surfaceEquiv`: the module is the value at the surface.
* `FactorizationHomology.Bridge.planeIn`, `labelsIn`: objects at one and at two planes.
* `FactorizationHomology.Bridge.readingElements`: the data of the surface beside a disc.

## Main results

* `FactorizationHomology.Bridge.nonempty_fstIso`: keeping the surface is the first projection.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op DiskFunctor

section Members

variable {k : Type w} [CommRing k] {X X₀ Y Y₀ : PrOp.Fam.{w} k} {A B : Pr.{w, w, w + 1} k}

/-- The object of a category as one of the product of its one-member family. -/
abbrev singleIn (A : Pr.{w, w, w + 1} k) : A.carrier ⥤ (single A).total :=
  Functor.pi' fun _ : Fin 1 => 𝟭 A.carrier

/-- The labels of two objects as an object of the product of the family of two. -/
abbrev pairLabels (A : Pr.{w, w, w + 1} k) : (Fin 2 → A.carrier) ⥤ (pair A A).total :=
  Functor.pi' fun j => match j with
    | 0 => Pi.eval (fun _ : Fin 2 => A.carrier) 0
    | 1 => Pi.eval (fun _ : Fin 2 => A.carrier) 1

theorem singleIn_totalCast_singleVal (h : X = single A) :
    (singleIn A ⋙ totalCast h.symm) ⋙ totalCast h ⋙ singleVal A = 𝟭 _ := by
  subst h
  rfl

theorem singleVal_singleIn_totalCast (h : X = single A) :
    (totalCast h ⋙ singleVal A) ⋙ singleIn A ⋙ totalCast h.symm = 𝟭 _ := by
  subst h
  exact eval_comp_pi' A

/-- A category is the product of a family that is its one-member family. -/
def singleEquiv (h : X = single A) : A.carrier ≌ X.total :=
  CategoryTheory.Equivalence.mk (singleIn A ⋙ totalCast h.symm) (totalCast h ⋙ singleVal A)
    (eqToIso (singleIn_totalCast_singleVal h).symm) (eqToIso (singleVal_singleIn_totalCast h))

theorem isEquivalence_pairFunctor (A B : Pr.{w, w, w + 1} k) :
    (pairFunctor A B).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (pairFunctor A B)
    (Functor.prod' (pairFst A B) (pairSnd A B)) (Iso.refl _)
    (eqToIso (prod'_eval_comp_pairFunctor A B))).isEquivalence_functor

/-- A morphism between families equal to given ones is a morphism between these. -/
theorem exists_arr_eq (f : X ⟶ Y) (hX : X = X₀) (hY : Y = Y₀) :
    ∃ f₀ : X₀ ⟶ Y₀, (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩ := by
  subst hX hY
  exact ⟨f, rfl⟩

/-- Equal morphisms keep the same members. -/
theorem index_ne_none_of_arr_eq {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀}
    (h : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀) (hY : Y = Y₀) (i : Fin X₀.1) :
    Hom.index f₀ i ≠ none ↔ Hom.index f (Fin.cast (congrArg Sigma.fst hX).symm i) ≠ none := by
  subst hX hY
  obtain rfl : f = f₀ := by simpa using h
  rfl

/-- A morphism to one category is its functor of all variables, put in the product. -/
theorem functor_eq_multi_comp_singleIn (f : X ⟶ single B) :
    Hom.functor f = Hom.multi f ⋙ singleIn B := by
  refine Eq.trans ?_ (congrArg (Hom.functor f ⋙ ·) (eval_comp_pi' B)).symm
  exact (Functor.comp_id _).symm

/-- The projection of a pair to its second member, put in the product. -/
theorem pairFunctor_comp_proj_one (A B : Pr.{w, w, w + 1} k) :
    pairFunctor A B ⋙ Hom.functor (Hom.proj (pair A B) 1) =
      CategoryTheory.Prod.snd A.carrier B.carrier ⋙ singleIn B :=
  Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

end Members

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] (hS : SendsAttachmentsTo 𝔽 c A M)

/-- The module is the value at the surface. -/
def surfaceEquiv : M.carrier ≌ (familiesReading 𝔽).obj ⟨single S, trivial⟩ :=
  singleEquiv (readObj_single hS)

/-- An object at one plane. -/
def planeIn : A.carrier ⥤ (familiesReading 𝔽).obj ⟨Disk2Op.planes 1, trivial⟩ :=
  singleIn A ⋙ totalCast (readObj_planes_one hS).symm

/-- Two objects at two planes. -/
def labelsIn : (Fin 2 → A.carrier) ⥤ (familiesReading 𝔽).obj ⟨Disk2Op.planes 2, trivial⟩ :=
  pairLabels A ⋙ totalCast (readObj_planes_two hS).symm

theorem isEquivalence_planeIn : (planeIn hS).IsEquivalence :=
  (singleEquiv (readObj_planes_one hS)).isEquivalence_functor

/-- The object of a pair beside a disc. -/
def pairIn : M.carrier × A.carrier ⥤ (familiesReading 𝔽).obj ⟨withDisk S, trivial⟩ :=
  pairFunctor M A ⋙ totalCast (readObj_withDisk hS).symm

theorem isEquivalence_pairIn : (pairIn hS).IsEquivalence := by
  have := isEquivalence_pairFunctor M A
  have := isEquivalence_totalCast (readObj_withDisk hS).symm
  exact inferInstanceAs (pairFunctor M A ⋙ totalCast _).IsEquivalence

/-- Keeping the disc is the second projection. -/
def pairInSndIso : pairIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
      (Y := ⟨Disk2Op.planes 1, trivial⟩) (Fam.memberHom (withDisk S) 1) ≅
    CategoryTheory.Prod.snd M.carrier A.carrier ⋙ planeIn hS :=
  castIn (f₀ := (Hom.proj (pair M A) 1 : pair M A ⟶ single A)) (arr_memberHom_one hS)
    (readObj_withDisk hS) (readObj_planes_one (A := A) hS) (pairFunctor_comp_proj_one M A)

/-- Attaching is acting. -/
def pairInAttachIso (hc : Surface.IsProperAtEnd c) :
    pairIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
      (Y := ⟨single S, trivial⟩) (attachHom c hc) ≅
    Functor.uncurry.obj (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙
      (surfaceEquiv hS).functor :=
  castIn (arr_attachHom hS hc) (readObj_withDisk hS) (readObj_single hS) (G := pairFunctor M A)
    (H := Functor.uncurry.obj (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙
      singleIn M) rfl

variable (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)

include h𝔽 in
/-- Keeping the surface is the first projection. -/
theorem nonempty_fstIso :
    Nonempty (pairIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
        (Y := ⟨single S, trivial⟩) (Fam.memberHom (withDisk S) 0) ≅
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ (surfaceEquiv hS).functor) := by
  have hD : (familiesData 𝔽).toHom ≫ PrOp.proj k =
      (familyPart IsFamily.{w}).ι ≫ OperadicNerve.proj _ _ := by
    rw [CellMap.toHom_ofHom]
    exact (Category.assoc _ _ _).trans (congrArg ((familyPart IsFamily.{w}).ι ≫ ·) h𝔽)
  obtain ⟨g₀, hg⟩ := exists_arr_eq (familiesReadHom 𝔽 (Fam.memberHom (withDisk S) 0))
    (readObj_withDisk hS) (readObj_single hS)
  have hkeep : ∀ i : Fin 2, Hom.index g₀ i = some (0 : Fin 1) → i = 0 := fun i hi => by
    have h := (ne_none_iff_of_readHom hD (X := ⟨withDisk S, trivial⟩)
      (Y := ⟨single S, trivial⟩) (Fam.memberHom (withDisk S) 0) _).1
      ((index_ne_none_of_arr_eq hg (readObj_withDisk hS) (readObj_single hS) i).1
        (by rw [hi]; exact Option.some_ne_none _))
    change OperadicNerve.Fam.Hom.index (Fam.memberHom (withDisk S) 0) _ ≠ none at h
    rw [OperadicNerve.Fam.index_memberHom] at h
    by_contra hne
    refine h (if_neg fun e => hne (Fin.ext ?_))
    exact congrArg Fin.val e
  obtain ⟨G, hG⟩ := exists_eval_factor g₀ (0 : Fin 2) hkeep
  have eg : pairFunctor M A ⋙ Hom.functor g₀ =
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ G ⋙ singleIn M := by
    rw [functor_eq_multi_comp_singleIn g₀, hG]
    rfl
  let e₁ : pairIn hS ⋙ (familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
        (Y := ⟨single S, trivial⟩) (Fam.memberHom (withDisk S) 0) ≅
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ G ⋙ (surfaceEquiv hS).functor :=
    Functor.isoWhiskerLeft (pairFunctor M A)
        (castBack hg (readObj_withDisk hS) (readObj_single hS)) ≪≫
      Functor.isoWhiskerRight (eqToIso eg) (totalCast (readObj_single hS).symm)
  have hw : besideDiskHom S ≫ Fam.memberHom (withDisk S) 0 = 𝟙 (single S) :=
    Subtype.ext (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (Fam.compComponent_inr_of_eq_inr _
        (Fam.memberHom_apply_self (withDisk S) 0)).trans
          (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.id_comp _)))))
  let eu : (surfaceEquiv hS).functor ⋙ (familiesReading 𝔽).app (X := ⟨single S, trivial⟩)
        (Y := ⟨withDisk S, trivial⟩) (besideDiskHom S) ≅
      CategoryTheory.Prod.sectL M.carrier (𝟙_ A.carrier) ⋙ pairIn hS :=
    Functor.isoWhiskerLeft (singleIn M) (castBack (arr_besideDiskHom hS) (readObj_single hS)
        (readObj_withDisk hS)) ≪≫
      Functor.isoWhiskerRight (eqToIso (Functor.pi_ext (singleIn M ⋙
          Hom.functor (actionUnitHom A M))
        (CategoryTheory.Prod.sectL M.carrier (𝟙_ A.carrier) ⋙ pairFunctor M A)
        fun j => by fin_cases j <;> rfl)) (totalCast (readObj_withDisk hS).symm)
  let e₂ : (surfaceEquiv hS).functor ≅ G ⋙ (surfaceEquiv hS).functor :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (surfaceEquiv hS).functor
        (((familiesReading 𝔽).mapId ⟨single S, trivial⟩).symm ≪≫
          (familiesReading 𝔽).mapComp (D := ⟨single S, trivial⟩) (D' := ⟨withDisk S, trivial⟩)
            (D'' := ⟨single S, trivial⟩) (besideDiskHom S) (Fam.memberHom (withDisk S) 0) _ hw) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eu _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁
  exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft _ e₂.symm⟩

variable {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (hc : Surface.IsProperAtEnd c)

include η₁ in
/-- Coordinates of one plane that are the given ones are equivalences. -/
theorem isEquivalence_one : K.one.IsEquivalence := by
  have := isEquivalence_planeIn hS
  exact Functor.isEquivalence_of_iso η₁.symm

include hS h𝔽 η₁ in
/-- Keeping the surface and keeping the disc are together an equivalence. -/
theorem isEquivalence_pairFst_prod'_snd :
    (((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩) (Y := ⟨single S, trivial⟩)
      (Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
        (Y := K.planesObj 1) (Fam.memberHom (withDisk S) 1))).IsEquivalence := by
  obtain ⟨e₀⟩ := nonempty_fstIso hS h𝔽
  have := isEquivalence_pairIn hS
  have := isEquivalence_one hS η₁
  let e₁ := pairInSndIso hS ≪≫ Functor.isoWhiskerLeft _ η₁.symm
  have : ((surfaceEquiv hS).functor.prod K.one).IsEquivalence :=
    ((surfaceEquiv hS).prod K.one.asEquivalence).isEquivalence_functor
  let i : pairIn hS ⋙ ((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩)
      (Y := ⟨single S, trivial⟩) (Fam.memberHom (withDisk S) 0)).prod'
      ((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩) (Y := K.planesObj 1)
        (Fam.memberHom (withDisk S) 1)) ≅ (surfaceEquiv hS).functor.prod K.one :=
    NatIso.ofComponents (fun p => Iso.prod (e₀.app p) (e₁.app p))
      fun f => Prod.ext (e₀.hom.naturality f) (e₁.hom.naturality f)
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (pairIn hS) _

/-- The surface beside a disc stands for the pairs of the action. -/
def readingElements : DiscElements K (surfaceEquiv hS)
    (MonoidalRightAction.curriedAction A.carrier M.carrier)
    (⟨withDisk S, trivial⟩ : {D // IsFamily.{w} D}) where
  fstBase := Fam.memberHom (withDisk S) 0
  sndBase := Fam.memberHom (withDisk S) 1
  attachBase := attachHom c hc
  value := pairIn hS
  fstIso := (nonempty_fstIso hS h𝔽).some
  sndIso := pairInSndIso hS ≪≫ Functor.isoWhiskerLeft _ η₁.symm
  attachIso := pairInAttachIso hS hc
  base_ext f g h₁ h₂ :=
    Fam.hom_ext_memberHom f g fun j => Fin.cases h₁ (fun i => Fin.cases h₂ (fun i => i.elim0) i) j
  exists_map {p q} a b := by
    have := isEquivalence_pairFst_prod'_snd hS h𝔽 η₁
    let P := ((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩) (Y := ⟨single S, trivial⟩)
      (Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app
        (X := ⟨withDisk S, trivial⟩) (Y := K.planesObj 1) (Fam.memberHom (withDisk S) 1))
    have h : P.map (P.preimage (X := p) (Y := q) (a, b)) = (a, b) := P.map_preimage _
    exact ⟨P.preimage (X := p) (Y := q) (a, b), congrArg Prod.fst h, congrArg Prod.snd h⟩
  map_ext {p q} φ ψ h₁ h₂ := by
    have := isEquivalence_pairFst_prod'_snd hS h𝔽 η₁
    exact (((familiesReading 𝔽).app (X := ⟨withDisk S, trivial⟩) (Y := ⟨single S, trivial⟩)
        (Fam.memberHom (withDisk S) 0)).prod' ((familiesReading 𝔽).app
          (X := ⟨withDisk S, trivial⟩) (Y := K.planesObj 1)
          (Fam.memberHom (withDisk S) 1))).map_injective (Prod.ext h₁ h₂)

end FactorizationHomology.Bridge

end
