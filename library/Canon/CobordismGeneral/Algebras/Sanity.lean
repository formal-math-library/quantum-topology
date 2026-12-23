import Canon.CobordismGeneral.Algebras
import Canon.HigherCat.HoCat.Sanity
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Tests of identities and composites of 1-morphisms

* The degenerate arrow is an identity, and in an (n+2)-fold Segal space both conditions are those
  of the homotopy category: a 1-morphism is an identity exactly when its class is one, and `h` is a
  composite of `f` and `g` exactly when the class of `f` followed by the class of `g` is the class
  of `h`. Composites exist, are unique up to equivalence, and identities are units for them.
* In the 2-fold Segal space of the 2-category with the objects and morphisms of a category and
  one 2-morphism between any two parallel morphisms, every endomorphism is an identity and every
  triangle is a composite; the ordered set `Fin 2` gives a composite between different objects.
* In the ordered bar construction of the natural numbers, where the 2-cells run only from smaller
  to larger numbers, some 1-morphism is no identity and enters no triangle with two identities:
  the composite of the 1-morphisms labelled `a` and `b` is the one labelled `a + b` and no other
  labelled one, and the one labelled `0` is the only labelled identity.
-/

namespace CobordismGeneral.AlgebrasSanity

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.HoCatSanity

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- Composites of 1-morphisms are composites of arrows in the sense used for the cells of the
3-category of finite tensor categories, read on the objects of the spaces of arrows. -/
theorem isCompositeArrow_iff_tensorCat {x y z : X.Obj} (f : hoCat (X.homSpace x y))
    (g : hoCat (X.homSpace y z)) (h : hoCat (X.homSpace x z)) :
    IsCompositeArrow X f g h ↔ TensorCat.IsCompositeArrow X f.as g.as h.as :=
  Iff.rfl

/-- The degenerate arrow is an identity, and it is a composite of itself with itself by the
degenerate witness, in any space. -/
theorem isIdentityArrow_idHom (x : X.Obj) :
    let i := hoCat.mk (X.idHom x)
    IsIdentityArrow X i ∧ IsCompositeArrow X i i i := by
  refine ⟨isEquivalentObj_self _ _, X.idComp x, ?_, ?_, ?_⟩
  · rw [show objMap (X.compFirst x x x) (X.idComp x) = X.idHom x from compFirst_idComp X x]
    exact isEquivalentObj_self _ _
  · rw [show objMap (X.compSecond x x x) (X.idComp x) = X.idHom x from compSecond_idComp X x]
    exact isEquivalentObj_self _ _
  · rw [show objMap (X.compComposite x x x) (X.idComp x) = X.idHom x from compComposite_idComp X x]
    exact isEquivalentObj_self _ _

/-- An identity gives the identity morphism of the homotopy category, in any space. -/
theorem homMk_eq_id {x : X.Obj} {a : hoCat (X.homSpace x x)} (h : IsIdentityArrow X a) :
    hoCat.homMk (X := X) a.as = 𝟙 (hoCat.mk x) :=
  (HigherCat.hoCat.homMk_eq_of_isEquivalentObj h).trans (HigherCat.hoCat.homMk_idHom x)

/-- The class of a composite is the composite of the classes, the first 1-morphism first, in any
space. -/
theorem homMk_comp_eq {x y z : X.Obj} {f : hoCat (X.homSpace x y)} {g : hoCat (X.homSpace y z)}
    {h : hoCat (X.homSpace x z)} (hh : IsCompositeArrow X f g h) :
    hoCat.homMk (X := X) f.as ≫ hoCat.homMk g.as = hoCat.homMk h.as := by
  obtain ⟨t, h₁, h₂, h₃⟩ := hh
  rw [← HigherCat.hoCat.homMk_eq_of_isEquivalentObj h₁, ← HigherCat.hoCat.homMk_eq_of_isEquivalentObj h₂,
    ← HigherCat.hoCat.homMk_eq_of_isEquivalentObj h₃, HigherCat.hoCat.homMk_comp]

variable (hX : IsNFoldSegal X)

include hX

/-- In an (n+2)-fold Segal space a 1-morphism is an identity exactly when its class is the
identity of its object in the homotopy category. -/
theorem isIdentityArrow_iff_homMk_eq_id {x : X.Obj} (a : hoCat (X.homSpace x x)) :
    IsIdentityArrow X a ↔ hoCat.homMk (X := X) a.as = 𝟙 (hoCat.mk x) :=
  ⟨homMk_eq_id, fun h => (hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).1
    (h.trans (HigherCat.hoCat.homMk_idHom x).symm)⟩

/-- Two composable 1-morphisms of an (n+2)-fold Segal space have a composite. -/
theorem exists_isCompositeArrow {x y z : X.Obj} (f : hoCat (X.homSpace x y))
    (g : hoCat (X.homSpace y z)) : ∃ h, IsCompositeArrow X f g h := by
  obtain ⟨t, h₁, h₂⟩ := hasComposites_of_isSegalSpace X hX.isSegalSpace_zeroSlice x y z
    (Quot.mk _ f.as) (Quot.mk _ g.as)
  exact ⟨hoCat.mk (objMap (X.compComposite x y z) t), t,
    ((equivalence_isEquivalentObj (hX.homSpace x y)).quot_mk_eq_iff _ _).1 h₁,
    ((equivalence_isEquivalentObj (hX.homSpace y z)).quot_mk_eq_iff _ _).1 h₂,
    (equivalence_isEquivalentObj (hX.homSpace x z)).refl _⟩

/-- In an (n+2)-fold Segal space `h` is a composite of `f` and `g` exactly when, in the homotopy
category, the class of `f` followed by the class of `g` is the class of `h`. -/
theorem isCompositeArrow_iff_homMk_comp_eq {x y z : X.Obj} (f : hoCat (X.homSpace x y))
    (g : hoCat (X.homSpace y z)) (h : hoCat (X.homSpace x z)) :
    IsCompositeArrow X f g h ↔
      hoCat.homMk (X := X) f.as ≫ hoCat.homMk g.as = hoCat.homMk h.as := by
  refine ⟨homMk_comp_eq, fun hh => ?_⟩
  obtain ⟨h', ht⟩ := exists_isCompositeArrow hX f g
  have e := (hoCat.homMk_eq_iff_of_isNFoldSegal hX h'.as h.as).1
    ((homMk_comp_eq ht).symm.trans hh)
  obtain ⟨t, h₁, h₂, h₃⟩ := ht
  exact ⟨t, h₁, h₂, (equivalence_isEquivalentObj (hX.homSpace x z)).trans h₃ e⟩

/-- Two composites of the same pair are equivalent. -/
theorem isEquivalentObj_of_isCompositeArrow_of_isCompositeArrow {x y z : X.Obj}
    {f : hoCat (X.homSpace x y)} {g : hoCat (X.homSpace y z)} {h h' : hoCat (X.homSpace x z)}
    (hh : IsCompositeArrow X f g h) (hh' : IsCompositeArrow X f g h') :
    IsEquivalentObj (X.homSpace x z) h.as h'.as :=
  (hoCat.homMk_eq_iff_of_isNFoldSegal hX _ _).1 ((homMk_comp_eq hh).symm.trans (homMk_comp_eq hh'))

/-- Identities are units for composites. -/
theorem isCompositeArrow_identity {x y : X.Obj} {i : hoCat (X.homSpace x x)}
    {j : hoCat (X.homSpace y y)} (hi : IsIdentityArrow X i) (hj : IsIdentityArrow X j)
    (f : hoCat (X.homSpace x y)) : IsCompositeArrow X i f f ∧ IsCompositeArrow X f j f :=
  ⟨(isCompositeArrow_iff_homMk_comp_eq hX i f f).2 (by rw [homMk_eq_id hi, Category.id_comp]),
    (isCompositeArrow_iff_homMk_comp_eq hX f j f).2 (by rw [homMk_eq_id hj, Category.comp_id])⟩

end General

section TwoDirections

/-- In the 2-fold Segal space of the 2-category with the objects and morphisms of a category and
one 2-morphism between any two parallel morphisms, every 1-morphism from an object to itself is
an identity and any triangle of 1-morphisms is a composite. -/
theorem isIdentityArrow_and_isCompositeArrow_chaoticNerve {C : Type u} [Category.{v} C]
    {x y z : C} :
    let X := chaoticNerve.obj (nerve C)
    let p := fun c : C => chaoticNerve.vertex (nerve C) (nerveEquiv.symm c)
    (∀ a : hoCat (X.homSpace (p x) (p x)), IsIdentityArrow X a) ∧
      ∀ (f : hoCat (X.homSpace (p x) (p y))) (g : hoCat (X.homSpace (p y) (p z)))
        (h : hoCat (X.homSpace (p x) (p z))), IsCompositeArrow X f g h := by
  intro X p
  obtain ⟨hX, hom⟩ := hoCat.chaoticNerve_hom C
  exact ⟨fun a => (isIdentityArrow_iff_homMk_eq_id hX a).2 ((hom x x).1.elim _ _),
    fun f g h => (isCompositeArrow_iff_homMk_comp_eq hX f g h).2 ((hom x z).1.elim _ _)⟩

/-- In the double nerve of the ordered set `Fin 2` there are 1-morphisms `0 ⟶ 0` and `0 ⟶ 1`
with a composite `0 ⟶ 1`. -/
theorem exists_isCompositeArrow_chaoticNerve_fin_two :
    let X := chaoticNerve.obj (nerve (Fin 2))
    let p := fun c : Fin 2 => chaoticNerve.vertex (nerve (Fin 2)) (nerveEquiv.symm c)
    ∃ (f : hoCat (X.homSpace (p 0) (p 0))) (g h : hoCat (X.homSpace (p 0) (p 1))),
      IsCompositeArrow X f g h := by
  intro X p
  obtain ⟨φ⟩ := hoCat.chaoticNerve_fin_two.1
  obtain ⟨a, -⟩ := HigherCat.hoCat.exists_eq_homMk (chaoticNerve_exists_comp (Fin 2)) φ
  exact ⟨hoCat.mk (X.idHom _), hoCat.mk a, hoCat.mk a,
    isIdentityArrow_and_isCompositeArrow_chaoticNerve.2 _ _ _⟩

/-- The ordered bar construction of the natural numbers has a 1-morphism whose class is not the
identity. -/
theorem exists_homMk_ne_id_orderedBar (x : (orderedBar 1 ℕ).Obj) :
    ∃ a : hoCat ((orderedBar 1 ℕ).homSpace x x),
      hoCat.homMk (X := orderedBar 1 ℕ) a.as ≠ 𝟙 (hoCat.mk x) := by
  have hP : ∀ a b : ℕ, a + b = 0 → a = 0 := fun a b h => by omega
  by_contra! hall
  have key : ∀ a : ℕ, hoCat.homOfEdge (x := x) (y := x) (orderedBarEdge ℕ a)
      ((subsingleton_orderedBar_zeroSlice ℕ).elim _ _)
      ((subsingleton_orderedBar_zeroSlice ℕ).elim _ _) = 𝟙 (hoCat.mk x) := fun _ =>
    hall (hoCat.mk _)
  exact absurd (hoCat.orderedBar_homOfEdge_injective ℕ hP x ((key 0).trans (key 1).symm))
    (by decide)

/-- The ordered bar construction of the natural numbers has a 1-morphism that is no identity,
that is no composite of two identities, and whose composite with an identity is none. -/
theorem exists_not_isIdentityArrow_orderedBar :
    ∀ x : (orderedBar 1 ℕ).Obj, ∃ a : hoCat ((orderedBar 1 ℕ).homSpace x x),
      let i := hoCat.mk ((orderedBar 1 ℕ).idHom x)
      ¬ IsIdentityArrow (orderedBar 1 ℕ) a ∧ ¬ IsCompositeArrow (orderedBar 1 ℕ) i i a ∧
        ¬ IsCompositeArrow (orderedBar 1 ℕ) a i i := by
  intro x
  obtain ⟨a, ha⟩ := exists_homMk_ne_id_orderedBar x
  have hid : hoCat.homMk (X := orderedBar 1 ℕ)
      (hoCat.mk ((orderedBar 1 ℕ).idHom x)).as = 𝟙 (hoCat.mk x) := HigherCat.hoCat.homMk_idHom x
  refine ⟨a, fun h => ha (homMk_eq_id h), fun h => ha ?_, fun h => ha ?_⟩
  · have e := homMk_comp_eq h
    rw [hid, Category.id_comp] at e
    exact e.symm
  · have e := homMk_comp_eq h
    rw [hid, Category.comp_id] at e
    exact e

/-- The label of the edge labelled by `a` is `a`. -/
theorem orderedBarEdge_apply_low_high (a : ℕ) (t : Fin 1) :
    ((orderedBarEdge ℕ a).obj t).1 (GridVertex.low _) (GridVertex.high _) = a := by
  refine (Eq.trans (b := (barSet.ofCube (k := 1) ℕ a).1
      (GridVertex.map (toCube initFunctor_cons_one) (GridVertex.low _))
      (GridVertex.map (toCube initFunctor_cons_one) (GridVertex.high _))) rfl ?_).trans
    ((barSet.cubeEquiv (k := 1) ℕ).apply_symm_apply a)
  show _ = (barSet.ofCube (k := 1) ℕ a).1 (fun _ => 0) fun _ => 1
  refine congrArg₂ (barSet.ofCube (k := 1) ℕ a).1 ?_ ?_ <;>
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- There is a triangle with edges labelled `a`, `b` and `a + b`. -/
theorem exists_triangle_orderedBar (a b : ℕ) :
    ∃ t : ((orderedBar 1 ℕ).zeroSlice _⦋2⦌) _⦋0⦌,
      ((orderedBar 1 ℕ).zeroSlice.δ 2).app (op ⦋0⦌) t = orderedBarEdge ℕ a ∧
      ((orderedBar 1 ℕ).zeroSlice.δ 0).app (op ⦋0⦌) t = orderedBarEdge ℕ b ∧
      ((orderedBar 1 ℕ).zeroSlice.δ 1).app (op ⦋0⦌) t = orderedBarEdge ℕ (a + b) := by
  let m : Fin 1 → SimplexCategory := (initFunctor 1).obj ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))
  let g : ℕ → ℕ := fun t => if t = 0 then 0 else if t = 1 then a else a + b
  let h : ℕ → ℕ → ℕ := fun s t => if s < t then g t - g s else 0
  have hh : ∀ s y t : ℕ, s ≤ y → y ≤ t → h s t = h s y + h y t := by
    intro s y t h1 h2; simp only [h, g]; split_ifs <;> omega
  let τ : (barSet 1 ℕ).obj (op m) := ⟨fun p q => h (p 0 : ℕ) (q 0 : ℕ), by
    refine ⟨fun p q ⟨i, hi⟩ => ?_, fun i p q y hp hq => ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact if_neg (not_lt.2 hi)
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      beta_reduce
      rw [Function.update_self, Function.update_self]
      exact hh _ _ _ hp hq⟩
  have key : ∀ (j : Fin 3) (c : ℕ),
      h ((SimplexCategory.δ (n := 1) j).toOrderHom 0 : ℕ)
        ((SimplexCategory.δ (n := 1) j).toOrderHom (1 : Fin 2) : ℕ) = c →
      ((orderedBar 1 ℕ).zeroSlice.δ j).app (op ⦋0⦌) ((Functor.const (Fin 1)).obj τ) =
        orderedBarEdge ℕ c := by
    intro j c hc
    apply functor_ext_of_preorder
    intro t
    refine barSet.ext_of_len_eq_one (fun i => ?_) ?_
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · exact hc.trans (orderedBarEdge_apply_low_high c t).symm
  refine ⟨(Functor.const (Fin 1)).obj τ, key 2 a ?_, key 0 b ?_, key 1 (a + b) ?_⟩
  all_goals simp [h, g, SimplexCategory.δ, Fin.succAbove]

/-- In the ordered bar construction of the natural numbers a composite of the 1-morphisms
labelled `a` and `b` is one labelled `a + b`, and no other. -/
theorem isCompositeArrow_orderedBar_iff (x : (orderedBar 1 ℕ).Obj) (a b c : ℕ) :
    let arr : ℕ → hoCat ((orderedBar 1 ℕ).homSpace x x) := fun e =>
      hoCat.mk (hoCat.edgeArrow (orderedBar 1 ℕ) (orderedBarEdge ℕ e)
        ((subsingleton_orderedBar_zeroSlice ℕ).elim _ _)
        ((subsingleton_orderedBar_zeroSlice ℕ).elim _ _))
    (IsCompositeArrow (orderedBar 1 ℕ) (arr a) (arr b) (arr c) ↔ c = a + b) ∧
      (IsIdentityArrow (orderedBar 1 ℕ) (arr c) ↔ c = 0) := by
  intro arr
  have hX : IsNFoldSegal (orderedBar 1 ℕ) := orderedBar_isNFoldSegal ℕ
  have hs := (subsingleton_orderedBar_zeroSlice ℕ)
  let H : ℕ → (hoCat.mk x ⟶ hoCat.mk x) := fun e => hoCat.homOfEdge (orderedBarEdge ℕ e)
        (hs.elim _ _) (hs.elim _ _)
  have inj : Function.Injective H := hoCat.orderedBar_homOfEdge_injective ℕ (fun _ _ h => by omega) x
  have hH : ∀ e, hoCat.homMk (X := orderedBar 1 ℕ) (arr e).as = H e := fun e => rfl
  have hadd : ∀ p q, H p ≫ H q = H (p + q) := by
    intro p q
    obtain ⟨t, h2, h0, h1⟩ := exists_triangle_orderedBar p q
    exact ((congrArg₂ (· ≫ ·) (hoCat.homOfEdge_congr _ h2.symm _ _ _ _)
      (hoCat.homOfEdge_congr _ h0.symm _ _ _ _)).trans
        (hoCat.homOfEdge_comp_of_triangle _ t (hs.elim _ _) (hs.elim _ _) (hs.elim _ _))).trans
      (hoCat.homOfEdge_congr _ h1 _ _ _ _)
  refine ⟨?_, ?_⟩
  · rw [isCompositeArrow_iff_homMk_comp_eq hX, hH, hH, hH, hadd]
    exact ⟨fun h => (inj h).symm, fun h => h ▸ rfl⟩
  · rw [isIdentityArrow_iff_homMk_eq_id hX, hH]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e := hadd c c
      rw [h, Category.id_comp, ← h] at e
      have := inj e
      omega
    · subst h
      have e0 : orderedBarEdge ℕ 0 =
          ((orderedBar 1 ℕ).zeroSlice.σ 0).app (op ⦋0⦌) ((orderedBar 1 ℕ).objZero x) := by
        apply functor_ext_of_preorder
        intro t
        refine barSet.ext_of_len_eq_one (fun i => ?_) ?_
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl
        · refine (orderedBarEdge_apply_low_high 0 t).trans ?_
          exact ((((orderedBar 1 ℕ).objZero x).obj t).2.1 _ _
            ⟨0, (Subsingleton.elim (α := Fin 1) _ _).le⟩).symm
      exact (hoCat.homOfEdge_congr _ e0 _ _ (hs.elim _ _) (hs.elim _ _)).trans (hoCat.homOfEdge_σ _ x _ _ _)

end TwoDirections

end CobordismGeneral.AlgebrasSanity
