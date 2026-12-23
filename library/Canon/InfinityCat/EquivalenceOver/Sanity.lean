/-
Tests for equivalences over a base.
-/
import Canon.InfinityCat.EquivalenceOver
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.PresentableFibration.Sanity
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.InfinityCat.OverObjectsTarget
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for equivalences over a base

An equivalence over a base has both maps to the base inner fibrations; between inner fibrations
the identity and every isomorphism over the base are equivalences over the base.  Over a point
the notion is the equivalence of infinity-categories.  The projection from the product of
`{0 < 1}` with the groupoid of two isomorphic objects is an equivalence over `{0 < 1}`, with a
section as inverse.  The inclusion of a point into `{0 < 1}` and the projection of `{0 < 1}` to
a point are not equivalences over a point.  The successor on the groupoid of uniquely isomorphic
natural numbers, seen over the group of integers by differences, is an equivalence of
infinity-categories commuting with the maps to the base which is not an equivalence over the
base.  An equivalence over the base is an equivalence on every fibre; the two endpoints of
`{0 < 1}` show that the converse fails, as their inclusion is bijective on each fibre but has no
inverse over `{0 < 1}`.  Between Cartesian fibrations over an infinity-category the equivalences
over the base are the maps over it that send Cartesian edges to Cartesian edges and are
equivalences on every fibre, and likewise between coCartesian fibrations.
-/

namespace InfinityCat

namespace EquivalenceOverSanity

universe u

open CategoryTheory SSet Simplicial EquivalenceSanity EquivalentOverSanity

variable {X Y S : SSet.{u}}

/-- Both maps to the base of an equivalence over it are inner fibrations. -/
theorem innerFibration_of_isEquivalenceOver {q : X ⟶ S} {q' : Y ⟶ S} {e : X ⟶ Y}
    (h : IsEquivalenceOver q q' e) : InnerFibration q ∧ InnerFibration q' := by
  obtain ⟨-, g, -, h₁, h₂⟩ := h
  exact ⟨h₁.innerFibration, h₂.innerFibration⟩

/-- An isomorphism over the base between inner fibrations is an equivalence over it. -/
theorem isEquivalenceOver_of_iso (q : X ⟶ S) (q' : Y ⟶ S) [InnerFibration q] [InnerFibration q']
    (e : X ≅ Y) (he : e.hom ≫ q' = q) : IsEquivalenceOver q q' e.hom :=
  ⟨he, e.inv, by rw [← he, e.inv_hom_id_assoc],
    e.hom_inv_id.symm ▸ areNaturallyEquivalentOver_refl q _,
    e.inv_hom_id.symm ▸ areNaturallyEquivalentOver_refl q' _⟩

/-- The identity of an inner fibration is an equivalence over its base. -/
theorem isEquivalenceOver_id (q : X ⟶ S) [InnerFibration q] : IsEquivalenceOver q q (𝟙 X) :=
  isEquivalenceOver_of_iso q q (Iso.refl X) (Category.id_comp q)

/-- Over a point the equivalences over the base are the equivalences of infinity-categories. -/
theorem isEquivalenceOver_point_iff (q : X ⟶ Δ[0]) (q' : Y ⟶ Δ[0]) (e : X ⟶ Y) :
    IsEquivalenceOver q q' e ↔ IsEquivalence e := by
  constructor
  · intro h
    obtain ⟨hq, hq'⟩ := innerFibration_of_isEquivalenceOver h
    obtain ⟨-, g, -, h₁, h₂⟩ := h
    exact ⟨(quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).2 hq,
      (quasicategory_iff_of_isTerminal q' stdSimplex.isTerminalObj₀).2 hq', g,
      areNaturallyEquivalent_of_over h₁, areNaturallyEquivalent_of_over h₂⟩
  · rintro ⟨hX, hY, g, h₁, h₂⟩
    have := (quasicategory_iff_of_isTerminal q stdSimplex.isTerminalObj₀).1 hX
    have := (quasicategory_iff_of_isTerminal q' stdSimplex.isTerminalObj₀).1 hY
    exact ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, g, stdSimplex.isTerminalObj₀.hom_ext _ _,
      (areNaturallyEquivalentOver_point_iff q).2 h₁, (areNaturallyEquivalentOver_point_iff q').2 h₂⟩

/-- An equivalence that is not an isomorphism: the projection from the product of `{0 < 1}` with
the groupoid of two isomorphic objects to `{0 < 1}` is an equivalence over `{0 < 1}`. -/
theorem isEquivalenceOver_fst :
    IsEquivalenceOver (nerveMap (CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool)))
      (nerveMap (𝟭 (Fin 2))) (nerveMap (CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool))) :=
  ⟨rfl, nerveMap (CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk false)), rfl,
    (areNaturallyEquivalentOver_nerveMap_iff _ (F := 𝟭 _)
      (G := CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool) ⋙
        CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk false))).2 ⟨NatIso.ofComponents
        (fun a => (Iso.refl a.1).prod (Codiscrete.iso a.2 (Codiscrete.mk false)))
        (fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
      fun _ => ⟨rfl, rfl⟩⟩,
    (areNaturallyEquivalentOver_nerveMap_iff _
      (F := CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk false) ⋙
        CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool)) (G := 𝟭 _)).2
      ⟨Iso.refl _, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- The inclusion of a point into `{0 < 1}` is not an equivalence over a point. -/
theorem not_isEquivalenceOver_point_interval :
    ¬ IsEquivalenceOver (nerveMap ((Functor.const (Fin 1)).obj (0 : Fin 1)))
      (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1)))
      (nerveMap ((Functor.const (Fin 1)).obj (0 : Fin 2))) := by
  rintro ⟨-, g, -, -, h₂⟩
  obtain ⟨G, rfl⟩ := nerveFunctor.{0, 0}.map_surjective
    (X := Cat.of (Fin 2)) (Y := Cat.of (Fin 1)) g
  obtain ⟨i, -⟩ := (areNaturallyEquivalentOver_nerveMap_iff _
    (F := G.toFunctor ⋙ (Functor.const (Fin 1)).obj (0 : Fin 2)) (G := 𝟭 _)).1 h₂
  have h : (1 : Fin 2) ≤ 0 := leOfHom (i.inv.app (1 : Fin 2))
  exact absurd h (by decide)

/-- The projection of `{0 < 1}` to a point is not an equivalence over a point. -/
theorem not_isEquivalenceOver_interval_point :
    ¬ IsEquivalenceOver (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1)))
      (nerveMap (𝟭 (Fin 1))) (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1))) := by
  rintro ⟨-, g, -, h₁, -⟩
  obtain ⟨G, rfl⟩ := nerveFunctor.{0, 0}.map_surjective
    (X := Cat.of (Fin 1)) (Y := Cat.of (Fin 2)) g
  obtain ⟨i, -⟩ := (areNaturallyEquivalentOver_nerveMap_iff _
    (F := 𝟭 _) (G := (Functor.const (Fin 2)).obj (0 : Fin 1) ⋙ G.toFunctor)).1 h₁
  let z : Fin 2 := G.toFunctor.obj (0 : Fin 1)
  have h₀ : z ≤ 0 := leOfHom (i.inv.app (0 : Fin 2))
  have h₁ : (1 : Fin 2) ≤ z := leOfHom (i.hom.app (1 : Fin 2))
  exact absurd (h₁.trans h₀) (by decide)

/-- The functor from the groupoid of uniquely isomorphic natural numbers to the group of
integers that sends the arrow from `a` to `b` to `b - a`. -/
def difference : Codiscrete ℕ ⥤ SingleObj (Multiplicative ℤ) where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd ((b.as : ℤ) - a.as)
  map_id a := congrArg Multiplicative.ofAdd (sub_self (a.as : ℤ))
  map_comp {a b c} _ _ := congrArg Multiplicative.ofAdd
    (show (c.as : ℤ) - a.as = ((c.as : ℤ) - b.as) + ((b.as : ℤ) - a.as) by omega)

/-- The successor on the groupoid of uniquely isomorphic natural numbers. -/
def successor : Codiscrete ℕ ⥤ Codiscrete ℕ where
  obj a := ⟨a.as + 1⟩
  map _ := ⟨⟩

/-- The successor commutes with the differences. -/
theorem successor_comp_difference :
    nerveMap successor ≫ nerveMap difference = nerveMap difference :=
  congrArg nerveMap (CategoryTheory.Functor.ext (F := successor ⋙ difference) (G := difference)
    (fun _ => rfl) fun a b f => by
      rw [eqToHom_refl, Category.id_comp]
      refine Eq.trans ?_ (Category.comp_id (difference.map f)).symm
      exact congrArg Multiplicative.ofAdd
        (show ((b.as + 1 : ℕ) : ℤ) - (a.as + 1 : ℕ) = (b.as : ℤ) - a.as by omega))

/-- The successor is an equivalence of infinity-categories. -/
theorem isEquivalence_successor : IsEquivalence (nerveMap successor) :=
  isEquivalence_nerveMap
    { functor := successor
      inverse := 𝟭 _
      unitIso := NatIso.ofComponents (fun _ => Codiscrete.iso _ _) (fun _ => rfl)
      counitIso := NatIso.ofComponents (fun _ => Codiscrete.iso _ _) (fun _ => rfl)
      functor_unitIso_comp := fun _ => rfl }

/-- The successor is not an equivalence over the integers: an inverse over the base would have
to send `0` to a number whose successor is at difference zero from `0`. -/
theorem not_isEquivalenceOver_successor :
    ¬ IsEquivalenceOver (nerveMap difference) (nerveMap difference) (nerveMap successor) := by
  rintro ⟨-, g, -, -, h₂⟩
  obtain ⟨G, rfl⟩ := nerveFunctor.{0, 0}.map_surjective
    (X := Cat.of (Codiscrete ℕ)) (Y := Cat.of (Codiscrete ℕ)) g
  obtain ⟨i, hi⟩ := (areNaturallyEquivalentOver_nerveMap_iff difference
    (F := G.toFunctor ⋙ successor) (G := 𝟭 _)).1 h₂
  obtain ⟨h, hm⟩ := hi ⟨0⟩
  rw [eqToHom_refl] at hm
  have h0 : ((0 : ℕ) : ℤ) - (((G.toFunctor.obj ⟨0⟩).as + 1 : ℕ) : ℤ) = 0 :=
    congrArg Multiplicative.toAdd hm
  omega

/-- An equivalence over the base restricts to an equivalence of the fibres over each vertex. -/
theorem exists_isEquivalence_fibre {q : X ⟶ S} {q' : Y ⟶ S} {e : X ⟶ Y}
    (h : IsEquivalenceOver q q' e) (s : S _⦋0⦌) :
    ∃ φ : (fibre q s : SSet.{u}) ⟶ (fibre q' s : SSet.{u}),
      φ ≫ (fibre q' s).ι = (fibre q s).ι ≫ e ∧ IsEquivalence φ := by
  obtain ⟨hq, hq'⟩ := innerFibration_of_isEquivalenceOver h
  exact ⟨InfinityCat.fibreMap e h.1 s, Straightening.fibreMap_ι _ _ _,
    h.isEquivalence_fibreMap s⟩

/-- The inclusion of the two endpoints into `{0 < 1}`, bijective on the fibres over `{0 < 1}`, is
not an equivalence over `{0 < 1}`: there is no edge above `0 < 1` to which an inverse could send
that edge. -/
theorem not_isEquivalenceOver_endpoints :
    ¬ IsEquivalenceOver (nerveMap (Discrete.functor (id : Fin 2 → Fin 2)))
      (nerveMap (𝟭 (Fin 2))) (nerveMap (Discrete.functor (id : Fin 2 → Fin 2))) := by
  rintro ⟨-, g, -, -, h₂⟩
  obtain ⟨G, rfl⟩ := nerveFunctor.{0, 0}.map_surjective
    (X := Cat.of (Fin 2)) (Y := Cat.of (Discrete (Fin 2))) g
  obtain ⟨i, -⟩ := (areNaturallyEquivalentOver_nerveMap_iff _
    (F := G.toFunctor ⋙ Discrete.functor (id : Fin 2 → Fin 2)) (G := 𝟭 _)).1 h₂
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have h : (G.toFunctor.obj (0 : Fin 2)).as = (G.toFunctor.obj (1 : Fin 2)).as :=
    Discrete.eq_of_hom (G.toFunctor.map f)
  have h₀ : (G.toFunctor.obj (0 : Fin 2)).as ≤ 0 := leOfHom (i.hom.app (0 : Fin 2))
  have h₁ : (1 : Fin 2) ≤ (G.toFunctor.obj (1 : Fin 2)).as := leOfHom (i.inv.app (1 : Fin 2))
  exact absurd ((h₁.trans h.ge).trans h₀) (by decide)

/-- **Equivalences of coCartesian fibrations.**  A map over a quasicategory between coCartesian
fibrations is an equivalence over it exactly when it sends coCartesian edges to coCartesian edges
and is an equivalence on every fibre. -/
theorem isEquivalenceOver_iff_fibrewise [Quasicategory S] {q : X ⟶ S} {q' : Y ⟶ S}
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q') {e : X ⟶ Y}
    (he : e ≫ q' = q) :
    IsEquivalenceOver q q' e ↔
      (∀ a, IsCoCartesianEdge q a → IsCoCartesianEdge q' (e.app _ a)) ∧
        ∀ s, IsEquivalence (fibreMap e he s) := by
  have := hq.1
  have := hq'.1
  refine ⟨fun h => ⟨(CatTransfer.exists_inverse_preserving hq hq' h).2.1,
    fun s => h.isEquivalence_fibreMap s⟩, fun ⟨hpres, hfib⟩ => ?_⟩
  subst he
  exact (isEquivalence_of_fibrewise hq' hq hpres hfib).isEquivalenceOver hq hq' rfl

/-- A Cartesian fibration over a quasicategory lifts invertible edges. -/
theorem isIsofibration_of_isCartesianFibration [Quasicategory S] {q : X ⟶ S}
    (hq : IsCartesianFibration q) : IsIsofibration q := by
  have := hq.1
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have : Quasicategory X := quasicategory_of_innerFibration q
  refine ⟨inferInstance, inferInstance, hq.1, fun x y f ⟨I⟩ => ?_⟩
  obtain ⟨z, e, ⟨J⟩, he⟩ := (isIsofibration_of_isCoCartesianFibration
    (PresentableFibrationSanity.isCoCartesianFibration_op hq)).exists_lift_to (opObjEquiv.symm x)
      (opEdge f) ((isInvertibleEdge_of_invStruct I).opEdge.nonempty_invStruct)
  let e' : Edge x (opObjEquiv z) := Edge.mk (opObjEquiv e.edge)
    (opObjEquiv.symm.injective ((op_δ (X := X) (i := 0) e.edge).symm.trans e.tgt_eq))
    (opObjEquiv.symm.injective ((op_δ (X := X) (i := 1) e.edge).symm.trans e.src_eq))
  have h : opEdge e' = e := Edge.ext (Equiv.symm_apply_apply _ _)
  exact ⟨_, e', ((isInvertibleEdge_opEdge_iff e').1
    (h ▸ isInvertibleEdge_of_invStruct J)).nonempty_invStruct, opObjEquiv.symm.injective he⟩

/-- **Equivalences of Cartesian fibrations** (Lurie, *Higher topos theory*, 3.1.3.5).  A map over
a quasicategory between Cartesian fibrations is an equivalence over it exactly when it sends
Cartesian edges to Cartesian edges and is an equivalence on every fibre. -/
theorem isEquivalenceOver_iff_fibrewise_cartesian [Quasicategory S] {q : X ⟶ S} {q' : Y ⟶ S}
    (hq : IsCartesianFibration q) (hq' : IsCartesianFibration q') {e : X ⟶ Y}
    (he : e ≫ q' = q) :
    IsEquivalenceOver q q' e ↔
      (∀ a, SSet.IsCartesianEdge q a → SSet.IsCartesianEdge q' (e.app _ a)) ∧
        ∀ s, IsEquivalence (fibreMap e he s) := by
  have := hq.1
  have := hq'.1
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory Y := quasicategory_of_innerFibration q'
  have : Quasicategory (opFunctor.obj X) := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj Y) := SSet.JoyalHorn.quasicategory_op
  have he' : opFunctor.map e ≫ opFunctor.map q' = opFunctor.map q :=
    (opFunctor.map_comp e q').symm.trans (congrArg opFunctor.map he)
  have ho := PresentableFibrationSanity.isCoCartesianFibration_op hq
  have ho' := PresentableFibrationSanity.isCoCartesianFibration_op hq'
  have key := isEquivalenceOver_iff_fibrewise ho ho' he'
  refine ⟨fun h => ⟨fun a ha => ?_, fun s => h.isEquivalence_fibreMap s⟩, fun ⟨hc, hf⟩ => ?_⟩
  · refine (isCartesianEdge_iff_isCoCartesianEdge_op _).2 ((key.1 ?_).1 (opObjEquiv.symm a)
      ((isCartesianEdge_iff_isCoCartesianEdge_op a).1 ha))
    exact h.isEquivalence.op.isEquivalenceOver ho ho' he'
  · refine (IsEquivalence.of_op (key.2 ⟨fun a ha => ?_, fun s => ?_⟩).isEquivalence)
      |>.isEquivalenceOver_of_isIsofibration (isIsofibration_of_isCartesianFibration hq)
        (isIsofibration_of_isCartesianFibration hq') he
    · exact (isCartesianEdge_iff_isCoCartesianEdge_op (opObjEquiv (e.app _ a))).1 (hc _
        ((isCartesianEdge_iff_isCoCartesianEdge_op (opObjEquiv a)).2 ha))
    · obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s
      have w : (fibreOpIso q s).hom ≫ fibreMap (opFunctor.map e) he' (opObjEquiv.symm s) =
        opFunctor.map (fibreMap e he s) ≫ (fibreOpIso q' s).hom := rfl
      have h := (hf s).op
      have := h.1
      have := h.2.1
      have := quasicategory_of_iso (fibreOpIso q s)
      have := quasicategory_of_iso (fibreOpIso q' s)
      exact (isEquivalence_of_isIso (fibreOpIso q s).hom).of_comp_left
        (w.symm ▸ h.comp (isEquivalence_of_isIso (fibreOpIso q' s).hom))

end EquivalenceOverSanity

end InfinityCat
