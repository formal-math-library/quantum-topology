import Canon.CobordismLurie.FirstHoCat
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.CobordismLurie.FirstHoCat.Complete
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.Nerve

/-!
# Tests of the homotopy category of the first direction

For a Segal space in one direction this is the homotopy category by generators and relations. For
the nerve of a category `C`, a simplicial space with discrete levels, the morphisms are those of
`C`, composition keeps its order and the category is equivalent to `C`. So with the permutations
of three letters as the arrows of one object composition does not commute, and in the ordered set
`0 < 1` there is no morphism from `1` to `0`, in particular `0` and `1` are not isomorphic.
Objects joined by a path are isomorphic, and the isomorphisms are the classes of the invertible
arrows. It is the category of classes of arrows of the Segal space of the first direction. Loops
of the space of objects count: in the constant space on the nerve of a group the endomorphisms of
the point are the group. In a complete space parallel arrows with one class are exactly the
isomorphic ones.
-/

namespace CobordismLurie.FirstHoCat

namespace Tests

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} {h : IsSegalSpace Y.zeroSlice}

/-- The objects are the objects of the space, each once. -/
theorem bijective_obj : Function.Bijective (FirstHoCat.obj : FirstHoCat Y h → Y.Obj) :=
  ⟨fun ⟨_⟩ ⟨_⟩ e => congrArg FirstHoCat.mk e, fun x => ⟨⟨x⟩, rfl⟩⟩

/-- The morphisms are the path components of the level `(0, …, 0)` of the space of arrows. -/
theorem hom_eq (a b : FirstHoCat Y h) :
    (a ⟶ b) = SSet.π₀ ((Y.homSpace a.obj b.obj).obj (op (zeroIndex n))) :=
  rfl

/-- The sides of a witness compose to its composite, the first side first. -/
theorem comp_of_witness {a b c : FirstHoCat Y h} (t : (Y.compSpace a.obj b.obj c.obj).Obj) :
    (show a ⟶ b from SSet.π₀.mk (objMap (Y.compFirst a.obj b.obj c.obj) t)) ≫
        (show b ⟶ c from SSet.π₀.mk (objMap (Y.compSecond a.obj b.obj c.obj) t)) =
      (show a ⟶ c from SSet.π₀.mk (objMap (Y.compComposite a.obj b.obj c.obj) t)) :=
  comp_eq ⟨t, rfl, rfl, rfl⟩

/-- Objects joined by a path in the space of objects are isomorphic: the points of the space,
not only their components, are the objects, and a path is an isomorphism between them. -/
theorem nonempty_iso_of_path {a b : FirstHoCat Y h} (e : SSet.Edge a.obj b.obj) :
    Nonempty (a ≅ b) := by
  obtain ⟨f, g, t, t', h₁, h₂, h₃, h₄, h₅, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge Y.zeroSlice
    (e.map (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
  exact ⟨{ hom := SSet.π₀.mk f
           inv := SSet.π₀.mk g
           hom_inv_id := comp_eq (w := 𝟙 a)
             ⟨t, congrArg SSet.π₀.mk h₁, congrArg SSet.π₀.mk h₂, congrArg SSet.π₀.mk h₃⟩
           inv_hom_id := comp_eq (w := 𝟙 b)
             ⟨t', congrArg SSet.π₀.mk h₄, congrArg SSet.π₀.mk h₅, SSet.π₀.sound e'⟩ }⟩

/-- The class of an arrow is an isomorphism exactly when the arrow is invertible in the Segal
space of the first direction. -/
theorem isIso_arrow_iff (a b : FirstHoCat Y h) (f : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Y.zeroSlice f = Y.objZero a.obj)
    (ht : edgeTarget Y.zeroSlice f = Y.objZero b.obj) :
    IsIso (show a ⟶ b from SSet.π₀.mk (mapSpace.point Y.zeroSlice f hs ht)) ↔
      IsInvertible Y.zeroSlice f := by
  refine Iff.trans ?_ (SegalPoint.isIso_arrowOf_iff h (x := ⟨Y.objZero a.obj⟩)
    (y := ⟨Y.objZero b.obj⟩) f hs ht)
  exact ⟨fun ⟨g, hg, hg'⟩ => ⟨g, hg, hg'⟩, fun ⟨g, hg, hg'⟩ => ⟨g, hg, hg'⟩⟩

/-- It is the category of classes of arrows of the Segal space of the first direction. -/
noncomputable def toSegalPoint : FirstHoCat Y h ⥤ SegalPoint h where
  obj a := ⟨Y.objZero a.obj⟩
  map u := u
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison with the category of classes of arrows of the first direction is an
equivalence. -/
theorem isEquivalence_toSegalPoint : (toSegalPoint (Y := Y) (h := h)).IsEquivalence where
  faithful := ⟨fun e => e⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun ⟨q⟩ => by
    let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
      fun j => Fin.cases (𝟙 _) (fun _ => 𝟙 _) j
    let t := toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))
    have hq : Y.objZero ((Y.map g.op).app (op ⦋0⦌) q) = q := by
      show (Y.map g.op ≫ Y.map t.op).app (op ⦋0⦌) q = q
      rw [← Y.map_comp, ← op_comp, show t ≫ g = 𝟙 _ from funext (Fin.cases
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        fun i => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _), op_id, Y.map_id]
      rfl
    exact ⟨⟨(Y.map g.op).app (op ⦋0⦌) q⟩, ⟨eqToIso (congrArg SegalPoint.mk hq)⟩⟩⟩

/-- In a complete (n+2)-fold Segal space two parallel arrows have one class exactly when they
are isomorphic in their space of arrows. -/
theorem arrows_iso_iff_of_complete {Z : NUpleSimplicialSpace.{u} (n + 2)}
    (hZ : IsCompleteNFoldSegal Z) {h₁ : IsSegalSpace Z.zeroSlice} (x y : Z.Obj)
    {h₂ : IsSegalSpace (Z.homSpace x y).zeroSlice} (a b : FirstHoCat (Z.homSpace x y) h₂) :
    Nonempty (a ≅ b) ↔
      (SSet.π₀.mk a.obj : (⟨x⟩ : FirstHoCat Z h₁).Hom ⟨y⟩) = SSet.π₀.mk b.obj := by
  have hY : IsCompleteNFoldSegal (Z.homSpace x y) := isCompleteNFoldSegal_homSpace hZ x y
  have : SSet.KanComplex ((Z.homSpace x y).obj (op (zeroIndex (n + 1)))) := hY.2.1 _
  refine nonempty_iso_iff_of_complete ?_ a b
  rw [← slice_first_eq_zeroSlice]
  have h0 : zeroAfter (0 : Fin (n + 1)) (zeroIndex (n + 1)) = zeroIndex (n + 1) :=
    funext fun j => by simp [zeroAfter]
  simpa only [h0] using hY.2.2 0 (zeroIndex (n + 1))

section Nerve

/-- The nerve of a category, with discrete levels, is a Segal space in its one direction. -/
theorem isSegalSpace_nerve (C : Type u) [Category.{v} C] :
    IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact (discreteSpace.isNFoldSegal_nerve C).1 0 _

variable {C : Type u} [Category.{u} C] {hC : IsSegalSpace (discreteSpace.obj (nerve C)).zeroSlice}

/-- For the nerve of a category the morphisms are those of the category. -/
theorem nerve_morphisms (x y : C) : Function.Bijective (ofHom hC (x := x) (y := y)) :=
  nerve_bijective x y

/-- For the nerve of a category composition keeps the order of the category. -/
theorem nerve_order {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ofHom hC f ≫ ofHom hC g = ofHom hC (f ≫ g) :=
  (nerve_comp f g).symm

/-- The category of the nerve of a category is equivalent to the category, by sending a morphism
to the class of its arrow. -/
theorem nonempty_equivalence_nerve :
    Nonempty (C ≌ FirstHoCat (discreteSpace.obj (nerve C)) hC) := by
  let F : C ⥤ FirstHoCat (discreteSpace.obj (nerve C)) hC :=
    { obj := ofObj hC
      map := fun f => ofHom hC f
      map_id := fun x => nerve_id x
      map_comp := fun f g => nerve_comp f g }
  have : F.Faithful := ⟨fun {x y} {_ _} e => (nerve_bijective x y).1 e⟩
  have : F.Full := ⟨fun {x y} => (nerve_bijective x y).2⟩
  have : F.EssSurj := ⟨fun ⟨a⟩ => ⟨nerveEquiv a,
    ⟨eqToIso (congrArg FirstHoCat.mk (nerveEquiv.symm_apply_apply a))⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence⟩

/-- For a Segal space in one direction it is the homotopy category by generators and
relations. -/
theorem isEquivalence_toHoCat_one {Z : NUpleSimplicialSpace.{u} 1}
    {hZ : IsSegalSpace Z.zeroSlice} : (toHoCat (Y := Z) (h := hZ)).IsEquivalence :=
  isEquivalence_toHoCat

end Nerve

/-- In the constant space on the nerve of the permutations of three letters, which has one object,
the endomorphisms are the permutations: loops of the space of objects give morphisms. -/
theorem loops_count :
    ∃ hK : IsSegalSpace (NUpleSimplicialSpace.zeroSlice ((Functor.const _).obj
        (nerve (SingleObj (Equiv.Perm (Fin 3)))) : NUpleSimplicialSpace.{0} 1)),
      Nonempty (((⟨ComposableArrows.mk₀ (SingleObj.star _)⟩ : FirstHoCat _ hK) ⟶
        ⟨ComposableArrows.mk₀ (SingleObj.star _)⟩) ≃ Equiv.Perm (Fin 3)) := by
  have := kanComplex_nerve_of_groupoid (SingleObj (Equiv.Perm (Fin 3)))
  exact ⟨isSegalSpace_const (K := nerve (SingleObj (Equiv.Perm (Fin 3)))),
    GroupNerve.nonempty_equiv_π₀_mapSpace _⟩

/-- For the group of permutations of three letters two endomorphisms do not commute. -/
theorem exists_comp_ne_comp :
    ∃ hC : IsSegalSpace (discreteSpace.obj (nerve (SingleObj (Equiv.Perm (Fin 3))))).zeroSlice,
      ∃ φ ψ : (⟨nerveEquiv.symm (SingleObj.star _)⟩ : FirstHoCat _ hC) ⟶
        ⟨nerveEquiv.symm (SingleObj.star _)⟩, φ ≫ ψ ≠ ψ ≫ φ := by
  let f : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ := Equiv.swap (0 : Fin 3) 1
  let g : SingleObj.star (Equiv.Perm (Fin 3)) ⟶ SingleObj.star _ := Equiv.swap (1 : Fin 3) 2
  refine ⟨isSegalSpace_nerve _, ofHom _ f, ofHom _ g, ?_⟩
  rw [← nerve_comp, ← nerve_comp]
  intro e
  exact absurd (show Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 =
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 from (nerve_bijective _ _).1 e) (by decide)

/-- In the ordered set `0 < 1` there is a morphism from `0` to `1` and none back. -/
theorem fin_two :
    ∃ hC : IsSegalSpace (discreteSpace.obj (nerve (Fin 2))).zeroSlice,
      Nonempty ((⟨nerveEquiv.symm 0⟩ : FirstHoCat _ hC) ⟶ ⟨nerveEquiv.symm 1⟩) ∧
        IsEmpty ((⟨nerveEquiv.symm 1⟩ : FirstHoCat _ hC) ⟶ ⟨nerveEquiv.symm 0⟩) := by
  refine ⟨isSegalSpace_nerve _, ⟨ofHom _ (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩,
    ⟨fun φ => ?_⟩⟩
  obtain ⟨f, -⟩ := (nerve_bijective (1 : Fin 2) 0).2 φ
  exact absurd (leOfHom f) (by decide)

/-- In the ordered set `0 < 1` the two objects are not isomorphic. -/
theorem fin_two_not_iso :
    ∃ hC : IsSegalSpace (discreteSpace.obj (nerve (Fin 2))).zeroSlice,
      IsEmpty ((⟨nerveEquiv.symm 0⟩ : FirstHoCat _ hC) ≅ ⟨nerveEquiv.symm 1⟩) :=
  fin_two.imp fun _ h => ⟨fun i => h.2.false i.inv⟩

end Tests

end CobordismLurie.FirstHoCat
