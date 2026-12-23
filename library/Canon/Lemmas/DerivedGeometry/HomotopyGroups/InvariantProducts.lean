import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ValuesPresheaf
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Product invariants and products in the homotopy category

An invariant of Kan complexes that depends on maps only up to homotopy takes one value on maps of
one class in the homotopy category.  If it takes contractible spaces to points and binary
homotopy products to products, it takes all finite products of the homotopy category to products.

## Main results

* `DerivedGeometry.map_eq_of_homotopyHom_eq`: maps of one class have one value.
* `DerivedGeometry.IsProductInvariant.bijective_map_of_isLimit_fan`: finite products go to
  products.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory Limits
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open InfinityCat.SpacesProduct (edgeOfHom exists_edgeOfHom_eq exists_vertexOf_eq tensor projFst
  projSnd pointKan homotopyHom_edgeOfHom_comp nonempty_isTerminal_point)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {P : Kan.{u} ⥤ Type u}

/-- An invariant that is constant on edges takes one value on maps of one class in the homotopy
category. -/
theorem map_eq_of_homotopyHom_eq (hP : CoherentNerve.IsConstantOnEdges P) {X Y : Kan.{u}}
    {f g : X ⟶ Y} (h : homotopyHom (edgeOfHom f) = homotopyHom (edgeOfHom g)) :
    P.map f = P.map g := by
  obtain ⟨H⟩ := (homotopyHom_edgeOfHom_eq_iff f g).1 h
  obtain ⟨e, h₁, h₀⟩ := InfinityCat.exists_sHomEdge_of_homotopy H
  have key := hP e
  rwa [h₁, h₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at key

/-- A family of Kan complexes has a product in the homotopy category that an invariant takes to
the product of the values. -/
theorem IsProductInvariant.exists_product (hP : IsProductInvariant P) :
    ∀ {n : ℕ} (Y : Fin n → Kan.{u}), ∃ (Z : Kan.{u}) (p : ∀ i, Z ⟶ Y i),
      (∀ W : Kan.{u}, Function.Bijective
        fun (v : homotopyObj (CoherentNerve.vertexOf W) ⟶ homotopyObj (CoherentNerve.vertexOf Z))
          i => v ≫ homotopyHom (edgeOfHom (p i))) ∧
        Function.Bijective fun c i => P.map (p i) c := by
  intro n
  induction n with
  | zero =>
    intro Y
    refine ⟨pointKan, fun i => i.elim0, fun W => ?_, ?_⟩
    · obtain ⟨t⟩ := nonempty_isTerminal_point.{u}
      exact ⟨fun v v' _ => t.hom_ext v v', fun m => ⟨t.from _, funext fun i => i.elim0⟩⟩
    · have : IsIso (toUnit pointKan.{u}.obj) :=
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
          toUnit_unique _ _⟩
      obtain ⟨hU⟩ := hP.2.1 pointKan.{u} (isHomotopyEquivalence_of_isIso _)
      exact ⟨fun c d _ => Subsingleton.elim c d, fun m => ⟨default, funext fun i => i.elim0⟩⟩
  | succ n ih =>
    intro Y
    obtain ⟨Z, p, hZ, hpb⟩ := ih fun i => Y i.succ
    have : IsIso (lift (projFst (Y 0) Z).hom (projSnd (Y 0) Z).hom) := by
      rw [show lift (projFst (Y 0) Z).hom (projSnd (Y 0) Z).hom = 𝟙 ((Y 0).obj ⊗ Z.obj) from
        lift_fst_snd]
      exact IsIso.id _
    have hE := isHomotopyEquivalence_of_isIso (lift (projFst (Y 0) Z).hom (projSnd (Y 0) Z).hom)
    have hb := (isHomotopyProduct_iff_isHomotopyEquivalence _ _).2 hE
    have hPb := hP.2.2 _ _ _ _ _ hE
    refine ⟨tensor (Y 0) Z, Fin.cases (projFst (Y 0) Z) fun i => projSnd (Y 0) Z ≫ p i,
      fun W => ⟨fun v v' h => ?_, fun m => ?_⟩, fun c c' h => ?_, fun m => ?_⟩
    · refine (hb W).1 (Prod.ext (congrFun h 0) ((hZ W).1 (funext fun i => ?_)))
      have hi := congrFun h i.succ
      simp only [Fin.cases_succ, ← homotopyHom_edgeOfHom_comp, ← Category.assoc] at hi
      exact hi
    · obtain ⟨v₂, hv₂⟩ := (hZ W).2 fun i => m i.succ
      obtain ⟨v, hv⟩ := (hb W).2 (m 0, v₂)
      refine ⟨v, funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst hv
      | succ i =>
        simp only [Fin.cases_succ, ← homotopyHom_edgeOfHom_comp, ← Category.assoc]
        rw [show v ≫ homotopyHom (edgeOfHom (projSnd (Y 0) Z)) = v₂ from congrArg Prod.snd hv]
        exact congrFun hv₂ i
    · refine hPb.1 (Prod.ext (congrFun h 0) (hpb.1 (funext fun i => ?_)))
      have hi := congrFun h i.succ
      simp only [Fin.cases_succ, Functor.map_comp] at hi
      exact hi
    · obtain ⟨c₂, hc₂⟩ := hpb.2 fun i => m i.succ
      obtain ⟨c, hc⟩ := hPb.2 (m 0, c₂)
      refine ⟨c, funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => exact congrArg Prod.fst hc
      | succ i =>
        simp only [Fin.cases_succ, Functor.map_comp]
        refine (congrArg (P.map (p i)) (?_ : P.map (projSnd (Y 0) Z) c = c₂)).trans (congrFun hc₂ i)
        exact congrArg Prod.snd hc

/-- **An invariant that preserves binary products preserves finite products of the homotopy
category.** -/
theorem IsProductInvariant.bijective_map_of_isLimit_fan (hP : IsProductInvariant P) {n : ℕ}
    {X : Kan.{u}} {Y : Fin n → Kan.{u}} (f : ∀ i, X ⟶ Y i) {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    {y : Fin n → SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (e : ∀ i, SSet.Edge x (y i))
    (hx : CoherentNerve.vertexOf X = x) (hy : ∀ i, CoherentNerve.vertexOf (Y i) = y i)
    (he : ∀ i, (e i).edge = (edgeOfHom (f i)).edge)
    (hlim : Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i)))) :
    Function.Bijective fun (c : P.obj X) i => P.map (f i) c := by
  obtain rfl : y = fun i => CoherentNerve.vertexOf (Y i) := funext fun i => (hy i).symm
  subst hx
  obtain rfl : e = fun i => edgeOfHom (f i) := funext fun i => SSet.Edge.ext (he i)
  obtain ⟨L⟩ := hlim
  obtain ⟨Z, p, hZ, hpb⟩ := hP.exists_product Y
  obtain ⟨v, hv⟩ := TwoCells.exists_homMk_eq
    (L.lift (Fan.mk _ fun i => homotopyHom (edgeOfHom (p i))))
  obtain ⟨φ, rfl⟩ := exists_edgeOfHom_eq v
  obtain ⟨w, hw⟩ := (hZ X).2 fun i => homotopyHom (edgeOfHom (f i))
  obtain ⟨w, rfl⟩ := TwoCells.exists_homMk_eq w
  obtain ⟨ψ, rfl⟩ := exists_edgeOfHom_eq w
  have hφ : ∀ i, homotopyHom (edgeOfHom (φ ≫ f i)) = homotopyHom (edgeOfHom (p i)) := fun i =>
    (homotopyHom_edgeOfHom_comp _ _).symm.trans ((congrArg (· ≫ _) hv).trans (L.fac _ ⟨i⟩))
  have hψ : ∀ i, homotopyHom (edgeOfHom (ψ ≫ p i)) = homotopyHom (edgeOfHom (f i)) := fun i =>
    (homotopyHom_edgeOfHom_comp _ _).symm.trans (congrFun hw i)
  have h₁ : homotopyHom (edgeOfHom (ψ ≫ φ)) = homotopyHom (edgeOfHom (𝟙 X)) := by
    refine L.hom_ext fun ⟨i⟩ => ?_
    refine (homotopyHom_edgeOfHom_comp _ _).trans (Eq.trans ?_
      (homotopyHom_edgeOfHom_comp _ _).symm)
    rw [Category.assoc, ← homotopyHom_edgeOfHom_comp ψ, hφ, homotopyHom_edgeOfHom_comp,
      Category.id_comp]
    exact hψ i
  have h₂ : homotopyHom (edgeOfHom (φ ≫ ψ)) = homotopyHom (edgeOfHom (𝟙 Z)) := by
    refine (hZ Z).1 (funext fun i => ?_)
    refine (homotopyHom_edgeOfHom_comp _ _).trans (Eq.trans ?_
      (homotopyHom_edgeOfHom_comp _ _).symm)
    rw [Category.assoc, ← homotopyHom_edgeOfHom_comp φ, hψ, homotopyHom_edgeOfHom_comp,
      Category.id_comp]
    exact hφ i
  have hmap : ∀ {A B : Kan.{u}} {a b : A ⟶ B}, homotopyHom (edgeOfHom a) = homotopyHom (edgeOfHom b) →
      ∀ c, P.map a c = P.map b c := fun h c =>
    ConcreteCategory.congr_hom (map_eq_of_homotopyHom_eq hP.constant h) c
  have key : (fun (c : P.obj X) i => P.map (f i) c) =
      (fun c i => P.map (p i) c) ∘ P.map ψ := funext fun c => funext fun i => by
    simpa using (hmap (hψ i) c).symm
  rw [key]
  refine hpb.comp (Function.bijective_iff_has_inverse.2 ⟨P.map φ, fun c => ?_, fun c => ?_⟩)
  · simpa using hmap h₁ c
  · simpa using hmap h₂ c

end DerivedGeometry

end
