import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.ArrowClasses
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Cells
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Morphisms of the homotopy category as classes of 1-morphisms

The morphisms of the homotopy category of the truncation to one direction of a symmetric monoidal
complete 3-fold Segal space have classes of 1-morphisms. A morphism between objects of a part on a
closed set of classes comes from the part when it is composed of isomorphisms and of morphisms
whose classes are in the set, as the class of an isomorphism is that of an identity.

## Main definitions and results

* `FusionFieldTheory.Dualizable.truncOne`: the truncation to one direction.
* `FusionFieldTheory.Dualizable.IsBuilt`: composites of isomorphisms and members of a set.
* `FusionFieldTheory.Dualizable.exists_map_eq_of_isBuilt`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow.DimensionTwo.DualPart (hoArrow_map_injective)

namespace FusionFieldTheory.Dualizable

/-- The truncation to one direction. -/
abbrev truncOne (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  (A ⋙ truncation 2 1) ⋙ truncation 1 1

/-- The truncation to one direction is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_truncOne {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) : IsSymmetricMonoidalComplete (truncOne A) :=
  CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
    (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hA)

/-- Truncation changes neither the objects nor the 1-morphisms of the bar construction. -/
theorem cells_one_truncOne (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (deloopingSpace (truncOne A)).cells 1 = (deloopingSpace A).cells 1 :=
  (CobordismGeneral.Slices.cells_one_deloopingSpace_truncation le_rfl (A ⋙ truncation 2 1)).trans
    (CobordismGeneral.Slices.cells_one_deloopingSpace_truncation (by decide) A)

/-- The index of a level of the truncation. -/
abbrev truncLevel (K : Fin 1 → SimplexCategory) : Fin 3 → SimplexCategory :=
  (appendZeroFunctor 2 1).obj ((appendZeroFunctor 1 1).obj K)

/-- The vertex of the index of the objects of the truncation. -/
abbrev truncVertex : zeroIndex 3 ⟶ truncLevel (zeroIndex 1) := fun j => match j with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- The index of the morphisms of the truncation. -/
abbrev truncArrowIndex : Fin 3 → SimplexCategory :=
  truncLevel ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))

/-- The index of the 1-morphisms, compared with that of the morphisms of the truncation. -/
abbrev truncEdge : edgeIndex ⟶ truncArrowIndex := fun j => match j with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The class of an object of the truncation. -/
def objClass (p : hoCat ((truncOne A).obj (1 : ℕ))) : ObjClasses A :=
  SSet.π₀.mk (((A.obj (1 : ℕ)).map truncVertex.op).app (op ⦋0⦌) p.as)

variable (hA : IsSymmetricMonoidalComplete A)

/-- The class of 1-morphisms of a morphism of the truncation. -/
noncomputable def truncArrowClass {p q : hoCat ((truncOne A).obj (1 : ℕ))} (f : p ⟶ q) :
    EdgeClasses A :=
  SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncEdge.op)
    (hoArrow (isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hA).1 (1 : ℕ)) f).edgeClass

/-- The objects of a level `0` of the truncation, compared with the objects. -/
abbrev truncPoint : zeroIndex 3 ⟶ truncLevel ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) :=
  fun j => match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => 𝟙 _

/-- A morphism of indices into the morphisms of the truncation coming from one of simplices. -/
abbrev truncOperator {a b : SimplexCategory} (f : a ⟶ b) :
    truncLevel ((consFunctor 0).obj (a, zeroIndex 0)) ⟶
      truncLevel ((consFunctor 0).obj (b, zeroIndex 0)) :=
  (appendZeroFunctor 2 1).map ((appendZeroFunctor 1 1).map ((consFunctor 0).map
    ((f, 𝟙 _) : ((a, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
      (b, zeroIndex 0))))

/-- Restrictions compose on classes. -/
theorem mapπ₀_map_map {K L M : Fin 3 → SimplexCategory} (u : K ⟶ L) (v : M ⟶ K)
    (z : ((A.obj (1 : ℕ)).obj (op L)) _⦋0⦌) :
    SSet.mapπ₀ ((A.obj (1 : ℕ)).map v.op)
        (SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) z)) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (v ≫ u).op).app (op ⦋0⦌) z) := by
  rw [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]

/-- The class of an object, read at level `0` of the truncation. -/
theorem mapπ₀_truncPoint (p : hoCat ((truncOne A).obj (1 : ℕ))) :
    SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncPoint.op)
      (SSet.π₀.mk (((truncOne A).obj (1 : ℕ)).objZero p.as)) = objClass p :=
  (mapπ₀_map_map _ truncPoint p.as).trans (congrArg
    (fun u : zeroIndex 3 ⟶ truncLevel (zeroIndex 1) =>
      SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) p.as))
    (hom_three_ext (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)))

/-- An end of the class under a component of morphisms is read at level `0`. -/
theorem endClass_mapπ₀_truncEdge (i : Fin 2)
    (c : SSet.π₀ ((A.obj (1 : ℕ)).obj (op truncArrowIndex))) :
    endClass i (SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncEdge.op) c) =
      SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncPoint.op)
        (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (truncOperator (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op)
          c) := by
  obtain ⟨e, rfl⟩ := c.mk_surjective
  rw [endClass, SSet.mapπ₀_mk, SSet.mapπ₀_mk _ e, mapπ₀_map_map, mapπ₀_map_map]
  refine congrArg (fun u : zeroIndex 3 ⟶ truncArrowIndex =>
    SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) e)) ?_
  exact hom_three_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
    (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The ends of the class of a morphism are the classes of its source and target. -/
theorem endClass_truncArrowClass {p q : hoCat ((truncOne A).obj (1 : ℕ))} (f : p ⟶ q) :
    endClass 0 (truncArrowClass hA f) = objClass p ∧ endClass 1 (truncArrowClass hA f) = objClass q := by
  obtain ⟨h₀, h₁⟩ := mapπ₀_const_edgeClass
    (hoArrow (isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hA).1 (1 : ℕ)) f)
  exact ⟨(endClass_mapπ₀_truncEdge 0 _).trans
      ((congrArg (SSet.mapπ₀ _) h₀).trans (mapπ₀_truncPoint p)),
    (endClass_mapπ₀_truncEdge 1 _).trans
      ((congrArg (SSet.mapπ₀ _) h₁).trans (mapπ₀_truncPoint q))⟩

/-- A degenerate component has the class of an identity. -/
theorem mapπ₀_truncEdge_degenerate
    (c : SSet.π₀ ((A.obj (1 : ℕ)).obj (op (truncLevel ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))))) :
    SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncEdge.op)
        (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (truncOperator (SimplexCategory.σ (0 : Fin 1))).op) c) =
      idClass (SSet.mapπ₀ ((A.obj (1 : ℕ)).map truncPoint.op) c) := by
  obtain ⟨e, rfl⟩ := c.mk_surjective
  rw [idClass, SSet.mapπ₀_mk _ e, SSet.mapπ₀_mk _ e, mapπ₀_map_map, mapπ₀_map_map]
  refine congrArg (fun u : edgeIndex ⟶ truncLevel ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) =>
    SSet.π₀.mk (((A.obj (1 : ℕ)).map u.op).app (op ⦋0⦌) e)) ?_
  exact hom_three_ext (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

/-- The class of an isomorphism is that of an identity. -/
theorem truncArrowClass_of_isIso {p q : hoCat ((truncOne A).obj (1 : ℕ))} (f : p ⟶ q) [IsIso f] :
    truncArrowClass hA f = idClass (objClass p) := by
  have hT := isSymmetricMonoidalComplete_truncOne hA
  have hc : IsCompleteSegalSpace ((truncOne A).obj (1 : ℕ)).zeroSlice := by
    have := (hT.2 (1 : ℕ)).2.2 0 (zeroIndex 1)
    rwa [show zeroAfter (0 : Fin 1) (zeroIndex 1) = zeroIndex 1 from
      funext fun j => ite_self _, slice_first_eq_zeroSlice] at this
  have he := edgeClass_of_isIso hc _
    ((isIso_hoArrow_iff (isSegalSpace_zeroSlice hT.1 (1 : ℕ)) f).2 inferInstance)
  exact (congrArg (SSet.mapπ₀ _) he).trans
    ((mapπ₀_truncEdge_degenerate _).trans (congrArg idClass (mapπ₀_truncPoint p)))

/-- Morphisms built from isomorphisms and morphisms with classes in a set, by composition. -/
inductive IsBuilt (G : Set (EdgeClasses A)) :
    ∀ {p q : hoCat ((truncOne A).obj (1 : ℕ))}, (p ⟶ q) → Prop where
/-- An isomorphism. -/
| iso {p q : hoCat ((truncOne A).obj (1 : ℕ))} (e : p ≅ q) : IsBuilt G e.hom
/-- A morphism with class in the set. -/
| of {p q : hoCat ((truncOne A).obj (1 : ℕ))} (f : p ⟶ q) (h : truncArrowClass hA f ∈ G) : IsBuilt G f
/-- A composite. -/
| comp {p q r : hoCat ((truncOne A).obj (1 : ℕ))} {f : p ⟶ q} {g : q ⟶ r}
    (hf : IsBuilt G f) (hg : IsBuilt G g) : IsBuilt G (f ≫ g)

section Lift

variable {F : Set (EdgeClasses A)} (hF : IsClosedEdges F)
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)

/-- The map of truncations of a map. -/
abbrev truncMap (ι : D ⟶ A) : truncOne D ⟶ truncOne A :=
  Functor.whiskerRight (Functor.whiskerRight ι (truncation 2 1)) (truncation 1 1)

include hF hι in
/-- An object of the truncation comes from the part when its identity is in the set. -/
theorem exists_obj_eq {x : ((truncOne A).obj (1 : ℕ)).Obj}
    (h : idClass (objClass (hoCat.mk x)) ∈ F) :
    ∃ d, objMap ((truncMap ι).app (1 : ℕ)) d = x := by
  refine ((hι (1 : ℕ) _).2 x).2 fun g v => hF.mem_of_segalMorphism v x (fun β => ?_) g
  rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
    show v = toZero edgeIndex ≫ truncVertex from hom_three_ext
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)]
  refine (congrArg (· ∈ F) (edgeClass_toZero (𝟙 _) truncVertex x)).mpr ?_
  convert h using 2
  exact congrArg SSet.π₀.mk (congrArg (fun t => (t.app (op (zeroIndex 3))).app (op ⦋0⦌)
    (((A.obj (1 : ℕ)).map truncVertex.op).app (op ⦋0⦌) x)) (A.map_id _))

include hι in
/-- The identities of the objects of the part are in the set. -/
theorem idClass_objClass_mem (d : hoCat ((truncOne D).obj (1 : ℕ))) :
    idClass (objClass ((hoCat.map ((truncMap ι).app (1 : ℕ))).obj d)) ∈ F := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 d
  rw [hoCat.map_obj_mk]
  have h := ((hι (1 : ℕ) _).2 _).1 ⟨x, rfl⟩ (𝟙 _) (toZero edgeIndex ≫ truncVertex)
  rw [edgeClass_toZero] at h
  convert h using 2
  exact congrArg SSet.π₀.mk (congrArg (fun t => (t.app (op (zeroIndex 3))).app (op ⦋0⦌)
    (((A.obj (1 : ℕ)).map truncVertex.op).app (op ⦋0⦌)
      (objMap ((truncMap ι).app (1 : ℕ)) x))) (A.map_id _)).symm

include hA hD hι in
/-- A part is faithful on homotopy categories. -/
theorem faithful_map_truncMap : (hoCat.map ((truncMap ι).app (1 : ℕ))).Faithful := by
  have h := isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hA).1 (1 : ℕ)
  have h' := isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hD).1 (1 : ℕ)
  refine ⟨fun {p q} f g e => hoArrow_injective h'
    (hoArrow_map_injective (φ := zeroSliceFunctor.map ((truncMap ι).app (1 : ℕ)))
      (fun _ => (hι _ _).1) h.1 ?_)⟩
  rw [← hoArrow_map h' h, ← hoArrow_map h' h, e]

include hF hι in
/-- A component of morphisms of the truncation with class in the set is in the part. -/
theorem mem_range_of_truncEdge (e : ((A.obj (1 : ℕ)).obj (op truncArrowIndex)) _⦋0⦌)
    (he : SSet.π₀.mk (((A.obj (1 : ℕ)).map truncEdge.op).app (op ⦋0⦌) e) ∈ F) :
    e ∈ Set.range (((ι.app (1 : ℕ)).app (op truncArrowIndex)).app (op ⦋0⦌)) := by
  refine ((hι (1 : ℕ) _).2 e).2 fun g v => ?_
  have h := hasEdgesIn_steps hF (N := 0) (((A.obj (1 : ℕ)).map truncEdge.op).app (op ⦋0⦌) e)
    fun i => by
      obtain rfl : i = 0 := Fin.ext (by omega)
      refine (congrArg (· ∈ F) (congrArg SSet.π₀.mk ?_)).mpr he
      have hu : (cellIndexFunctor 1 3).map
          ((SimplexCategory.mkOfLe (0 : Fin 2) ((0 : Fin 2) ⊔ 1) le_sup_left, 𝟙 ⦋0⦌) :
            ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌)) = 𝟙 edgeIndex :=
        hom_three_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 =>
          match r with
          | 0 => rfl
          | 1 => rfl))) rfl rfl
      exact congrArg (fun u => (u.app (op ⦋0⦌))
        (((A.obj (1 : ℕ)).map truncEdge.op).app (op ⦋0⦌) e))
        ((congrArg (A.obj (1 : ℕ)).map (congrArg Quiver.Hom.op hu)).trans
          ((A.obj (1 : ℕ)).map_id (op edgeIndex)))
  have hv : withFirst (K := edgeIndex) (v 0) (𝟙 edgeIndex) ≫ truncEdge = v :=
    hom_three_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  exact hv ▸ edgeClass_map g _ truncEdge e ▸ h g _

include hF hD hι in
/-- A morphism between objects of the part with class in the set comes from the part. -/
theorem exists_map_eq {d d' : hoCat ((truncOne D).obj (1 : ℕ))}
    (f : (hoCat.map ((truncMap ι).app (1 : ℕ))).obj d ⟶
      (hoCat.map ((truncMap ι).app (1 : ℕ))).obj d')
    (hf : truncArrowClass hA f ∈ F) :
    ∃ f', (hoCat.map ((truncMap ι).app (1 : ℕ))).map f' = f := by
  have h := isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hA).1 (1 : ℕ)
  have h' := isSegalSpace_zeroSlice (isSymmetricMonoidalComplete_truncOne hD).1 (1 : ℕ)
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 d
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 d'
  let φ := zeroSliceFunctor.map ((truncMap ι).app (1 : ℕ))
  obtain ⟨b, hs, ht, hb⟩ := exists_hoArrow_map_eq (φ := φ) (fun _ => (hι _ _).1) (hoArrow h f)
    (x := ((truncOne D).obj (1 : ℕ)).objZero x) (y := ((truncOne D).obj (1 : ℕ)).objZero y)
    (zeroSliceFunctor_map_objZero _ x).symm (zeroSliceFunctor_map_objZero _ y).symm
    fun e he => mem_range_of_truncEdge hF hι e ((congrArg (· ∈ F)
      ((SSet.mapπ₀_mk _ e).symm.trans (congrArg (SSet.mapπ₀ _) he))).mpr hf)
  obtain ⟨f', hf'⟩ := exists_hoArrow_eq h' (p := hoCat.mk x) (q := hoCat.mk y) b hs ht
  exact ⟨f', hoArrow_injective h
    ((hoArrow_map h' h _ f').trans ((congrArg (HoArrow.map φ) hf').trans hb))⟩

include hF hD hι in
/-- A morphism from an object of the part built from isomorphisms and members ends in the part and
comes from it. -/
theorem exists_map_eq_of_isBuilt {G : Set (EdgeClasses A)} (hG : G ⊆ F)
    {p q : hoCat ((truncOne A).obj (1 : ℕ))} {f : p ⟶ q} (hf : IsBuilt hA G f)
    (d : hoCat ((truncOne D).obj (1 : ℕ))) (hd : (hoCat.map ((truncMap ι).app (1 : ℕ))).obj d = p) :
    ∃ (d' : hoCat ((truncOne D).obj (1 : ℕ)))
      (hd' : (hoCat.map ((truncMap ι).app (1 : ℕ))).obj d' = q) (f' : d ⟶ d'),
      (hoCat.map ((truncMap ι).app (1 : ℕ))).map f' = eqToHom hd ≫ f ≫ eqToHom hd'.symm := by
  induction hf generalizing d with
  | @iso p q e =>
    subst hd
    have hq : idClass (objClass q) ∈ F := by
      have he := truncArrowClass_of_isIso hA e.hom
      rw [show objClass q = objClass _ from (endClass_truncArrowClass hA e.hom).2.symm.trans
        ((congrArg (endClass 1) he).trans (endClass_idClass _ _))]
      exact idClass_objClass_mem hι d
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨z, rfl⟩ := exists_obj_eq hF hι hq
    refine ⟨hoCat.mk z, hoCat.map_obj_mk _ z, exists_map_eq hA hF hD hι _ ?_⟩
    rw [truncArrowClass_of_isIso]
    exact idClass_objClass_mem hι d
  | @of p q f h =>
    subst hd
    have hq : idClass (objClass q) ∈ F := by
      rw [← (endClass_truncArrowClass hA f).2]
      exact hF.ident _ (hG h) 1
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨z, rfl⟩ := exists_obj_eq hF hι hq
    refine ⟨hoCat.mk z, hoCat.map_obj_mk _ z, exists_map_eq hA hF hD hι _ ?_⟩
    unfold truncArrowClass at h ⊢
    rw [hoArrow_eqToHom_comp]
    exact hG h
  | @comp p q r f g _ _ ihf ihg =>
    obtain ⟨d₁, h₁, f', hf'⟩ := ihf d hd
    obtain ⟨d₂, h₂, g', hg'⟩ := ihg d₁ h₁
    refine ⟨d₂, h₂, f' ≫ g', ?_⟩
    rw [Functor.map_comp, hf', hg']
    simp

end Lift

end FusionFieldTheory.Dualizable
