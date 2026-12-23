import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.CoherentUnion
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# Outer faces and Segal spaces

A simplex of a Segal space is given, up to homotopy, by its first and last face, which have a face
in common.  So coherent transformations from a face of a simplex to a Segal space are given by their
restrictions to the first and last face of that face.

## Main results

* `HigherCat.IsSegalSpace.isHomotopyPullback_outerFaces`
* `HigherCat.IsSegalSpace.generates_outerFaces`
-/

open CategoryTheory Simplicial Opposite CobordismSingularities.Pullback

universe u

noncomputable section

namespace HigherCat

open Canon (mapSpace)

/-- In a Segal space a simplex is given by its first and last face, which have a face in common. -/
theorem IsSegalSpace.isHomotopyPullback_outerFaces {X : SimplicialObject SSet.{u}}
    (h : IsSegalSpace X) (n : ℕ) : IsHomotopyPullback (X.δ (n := n + 1) 0)
      (X.δ (n := n + 1) (Fin.last _)) (X.δ (n := n) (Fin.last _)) (X.δ (n := n) 0) := by
  have hR := (isHomotopyPullback_flip_iff _ _ _ _).1 (h.2 n 1)
  have hO := (isHomotopyPullback_flip_iff _ _ _ _).1 (h.2 (n + 1) 1)
  have e (k : ℕ) : X.δ (n := k) (Fin.last _) =
      X.map (SimplexCategory.subinterval (n := k + 1) 0 k (by omega)).op := by
    refine congrArg (fun t => X.map (Quiver.Hom.op t)) ?_
    ext i
    simp [SimplexCategory.subinterval, SimplexCategory.δ]
  rw [e, e]
  refine (isHomotopyPullback_paste_iff hR ?_).2 ?_
  · rw [← e, ← e]
    exact (X.δ_comp_δ (Fin.zero_le (Fin.last (n + 1)))).symm
  · have e₁ : X.δ (n := n + 1) 0 ≫ X.map (SimplexCategory.subinterval (n := n + 1) n 1 le_rfl).op =
        X.map (SimplexCategory.subinterval (n := n + 1 + 1) (n + 1) 1 le_rfl).op := by
      refine (X.map_comp _ _).symm.trans (congrArg (fun t => X.map (Quiver.Hom.op t)) ?_)
      ext i
      simp only [SimplexCategory.subinterval, SimplexCategory.δ]
      rfl
    have e₂ : X.δ (n := n) 0 ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op =
        X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op := by
      refine (X.map_comp _ _).symm.trans (congrArg (fun t => X.map (Quiver.Hom.op t)) ?_)
      ext i
      simp [SimplexCategory.δ]
    rw [e₁, e₂]
    exact hO

namespace coherentNat

variable {J : Type} [SmallCategory J] (H : J ⥤ SSet.{u}) {P Q : J ⥤ Type u} {j : J}

/-- An element of a diagram of sets as a map out of the diagram corepresented by its place. -/
def elementMap (x : P.obj j) : mapSpace.uliftCorep j ⟶ P ⋙ discrete where
  app i := discrete.map (↾fun f => P.map f.down x)
  naturality i i' f := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact Functor.map_comp_apply P t.down f x

/-- The value of a coherent transformation at an element, in the injective replacement. -/
def elementValue (x : P.obj j) :
    coherentNat (P ⋙ discrete) H ⟶ (Canon.InjectiveReplacement.obj H).obj j :=
  (Bridge.coherentNatIso _ H).hom ≫ mapSpace.precomp (elementMap x) _ ≫
    (mapSpace.evalUliftCorep j _).hom

theorem res_elementValue (α : P ⟶ Q) (x : P.obj j) :
    coherentNat.res α H ≫ elementValue H x = elementValue H (α.app j x) := by
  have h : elementMap x ≫ Functor.whiskerRight α discrete = elementMap (α.app j x) := by
    refine NatTrans.ext (funext fun i => SSet.hom_ext fun l =>
      ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact NatTrans.naturality_apply α t.down x
  rw [elementValue, elementValue, ← h, mapSpace.precomp_comp, ← Category.assoc,
    Bridge.precomp_coherentNatIso, Category.assoc, Category.assoc]

theorem elementValue_map (x : P.obj j) {i : J} (a : j ⟶ i) :
    elementValue H x ≫ (Canon.InjectiveReplacement.obj H).map a = elementValue H (P.map a x) := by
  have h : mapSpace.uliftCorepMap a ≫ elementMap x = elementMap (P.map a x) := by
    refine NatTrans.ext (funext fun i => SSet.hom_ext fun l =>
      ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact Functor.map_comp_apply P a t.down x
  rw [elementValue, elementValue, ← h, mapSpace.precomp_comp, Category.assoc, Category.assoc,
    Category.assoc, mapSpace.precomp_uliftCorepMap]

/-- Restriction to a smaller subdiagram in terms of the values at two elements. -/
theorem res_elementValue_of_map_eq {U V : Subfunctor P} (h : U ≤ V) {x : P.obj j} (hx : x ∈ V.obj j)
    {i : J} (a : j ⟶ i) {y : P.obj i} (hy : y ∈ U.obj i) (e : P.map a x = y) :
    coherentNat.res (Subfunctor.homOfLe h) H ≫ elementValue H (P := U.toFunctor) ⟨y, hy⟩ =
      elementValue H (P := V.toFunctor) ⟨x, hx⟩ ≫ (Canon.InjectiveReplacement.obj H).map a := by
  have h₁ := res_elementValue H (P := U.toFunctor) (Subfunctor.homOfLe h) ⟨y, hy⟩
  have h₂ := elementValue_map H (P := V.toFunctor) ⟨x, hx⟩ a
  have h₃ : (Subfunctor.homOfLe h).app i ⟨y, hy⟩ = V.toFunctor.map a ⟨x, hx⟩ :=
    Subtype.ext e.symm
  exact (h₁.trans (congrArg (elementValue H) h₃)).trans h₂.symm

/-- A transformation is given by its value at a universal element. -/
theorem isIso_elementValue (x : P.obj j) (h : ∀ i, Function.Bijective fun f : j ⟶ i => P.map f x) :
    IsIso (elementValue H x) := by
  have (i : J) : IsIso ((elementMap x).app i) := by
    have : IsIso (↾fun f : ULift.{u} (j ⟶ i) => P.map f.down x) :=
      (isIso_iff_bijective _).2 ((h i).comp Equiv.ulift.bijective)
    exact inferInstanceAs (IsIso (discrete.map (↾fun f : ULift.{u} (j ⟶ i) => P.map f.down x)))
  have : IsIso (elementMap x) := NatIso.isIso_of_isIso_app _
  have : IsIso (mapSpace.precomp (elementMap x) (Canon.InjectiveReplacement.obj H)) :=
    ⟨mapSpace.precomp (inv (elementMap x)) _, by
      rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id], by
      rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
  exact IsIso.comp_isIso

end coherentNat

open coherentNat SSet.stdSimplex

/-- An injective simplex is universal in the face that it fills. -/
theorem bijective_faceMap {m k : ℕ} {A : (Δ[m] : SSet.{u}).Subcomplex} (x : A.toSSet.obj (op ⦋k⦌))
    (hx : StrictMono (objEquiv x.1).toOrderHom)
    (hA : ∀ i, ∀ y ∈ A.obj i, ∀ t, (objEquiv y).toOrderHom t ∈ Set.range (objEquiv x.1).toOrderHom)
    (i : SimplexCategoryᵒᵖ) : Function.Bijective fun f : op ⦋k⦌ ⟶ i => A.toSSet.map f x := by
  refine ⟨fun f g hfg => Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun t => hx.injective ?_))), fun y => ?_⟩
  · exact congrArg (fun z => (objEquiv z.1).toOrderHom t) hfg
  · choose g hg using hA i y.1 y.2
    refine ⟨Quiver.Hom.op (SimplexCategory.Hom.mk ⟨g, fun s t hst => hx.le_iff_le.1 ?_⟩),
      Subtype.ext (objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext hg))))⟩
    rw [hg, hg]
    exact (objEquiv y.1).toOrderHom.monotone hst

/-- **Outer faces.**  Coherent transformations from a face of a simplex to a Segal space are given
by their restrictions to its first and last face. -/
theorem IsSegalSpace.generates_outerFaces {H : SimplicialObject SSet.{u}} (hH : IsSegalSpace H)
    {m : ℕ} {a d : Fin (m + 1)} (h : (a : ℕ) + 2 ≤ d) :
    coherentNat.Generates H (face ((Finset.Icc a d).erase a) ⊔ face ((Finset.Icc a d).erase d) :
      (Δ[m] : SSet.{u}).Subcomplex) (face (Finset.Icc a d)) := by
  have hK : ∀ k, SSet.KanComplex (H.obj k) := fun k => hH.1 k.unop.len
  have hZ : IsSegalSpace (Canon.InjectiveReplacement.obj H) :=
    (isSegalSpace_iff_of_isWeakEquivalence (Canon.InjectiveReplacement.unit H)
      (fun k => (Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit H _)) hH.1 fun k =>
          (Canon.InjectiveReplacement.isInjectivelyFibrant hK).kanComplex_obj _).1 hH
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
  let y {i : SimplexCategoryᵒᵖ} (x : (Δ[m] : SSet.{u}).obj i) (t : Fin (i.unop.len + 1)) : ℕ :=
    (objEquiv x).toOrderHom t
  -- transformations out of an interval are given by their values at its simplex
  have key {l c : ℕ} {A : (Δ[m] : SSet.{u}).Subcomplex} (x : (Δ[m] : SSet.{u}) _⦋l⦌)
      (hx : ∀ t, y x t = t + c + a)
      (hA : ∀ i, ∀ v ∈ A.obj i, ∀ t, a + c ≤ y v t ∧ y v t ≤ a + c + l) (h : x ∈ A.obj (op ⦋l⦌)) :
      IsWeakEquivalence (elementValue H (P := A.toSSet) ⟨x, h⟩) := by
    have := isIso_elementValue H (P := A.toSSet) ⟨x, h⟩ (bijective_faceMap _ (fun s t hst => by
      have := Fin.lt_def.1 hst
      exact Fin.lt_def.2 (((hx s).trans_lt (by omega)).trans_eq (hx t).symm)) fun i v hv t =>
        ⟨⟨y v t - c - a, by have := hA i v hv t; change _ < l + 1; omega⟩, Fin.ext ((hx _).trans (by
          have := hA i v hv t
          change y v t - c - a + c + a = y v t
          omega))⟩)
    exact isWeakEquivalence_of_isIso _
  have hmem {T : Finset (Fin (m + 1))} {i : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj i} :
      x ∈ (face T).obj i ↔ ∀ t, (objEquiv x).toOrderHom t ∈ T :=
    Finset.image_subset_iff.trans ⟨fun h t => h t (Finset.mem_univ t), fun h t _ => h t⟩
  have hA {i : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj i} :
      x ∈ (face (Finset.Icc a d)).obj i ↔ ∀ t, a ≤ y x t ∧ y x t ≤ d :=
    hmem.trans (forall_congr' fun t => Finset.mem_Icc)
  have hA₀ {i : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj i} :
      x ∈ (face ((Finset.Icc a d).erase a)).obj i ↔ ∀ t, a + 1 ≤ y x t ∧ y x t ≤ d :=
    hmem.trans (forall_congr' fun t => by
      rw [Finset.mem_erase, Finset.mem_Icc, ← and_assoc, ne_comm, and_comm (a := a ≠ _),
        ← lt_iff_le_and_ne]
      rfl)
  have hA₁ {i : SimplexCategoryᵒᵖ} {x : (Δ[m] : SSet.{u}).obj i} :
      x ∈ (face ((Finset.Icc a d).erase d)).obj i ↔ ∀ t, a ≤ y x t ∧ y x t < d :=
    hmem.trans (forall_congr' fun t => by
      rw [Finset.mem_erase, Finset.mem_Icc, and_comm, and_assoc, ← lt_iff_le_and_ne]
      rfl)
  let x : (Δ[m] : SSet.{u}) _⦋n + 2⦌ :=
    objEquiv.symm (SimplexCategory.subinterval a (n + 2) (by omega))
  have hx (t : Fin (n + 3)) : y x t = t + 0 + a := rfl
  let x₀ : (Δ[m] : SSet.{u}) _⦋n + 1⦌ := (Δ[m] : SSet.{u}).δ 0 x
  have hx₀ (t : Fin (n + 2)) : y x₀ t = t + 1 + a :=
    congrArg (fun s : Fin (n + 3) => (s : ℕ) + a) (Fin.succAbove_zero_apply t)
  let x₁ : (Δ[m] : SSet.{u}) _⦋n + 1⦌ := (Δ[m] : SSet.{u}).δ (Fin.last _) x
  have hx₁ (t : Fin (n + 2)) : y x₁ t = t + 0 + a :=
    congrArg (fun s : Fin (n + 3) => (s : ℕ) + a) (Fin.succAbove_last_apply t)
  let x₂ : (Δ[m] : SSet.{u}) _⦋n⦌ := (Δ[m] : SSet.{u}).δ (Fin.last _) x₀
  have hx₂ (t : Fin (n + 1)) : y x₂ t = t + 1 + a :=
    (congrArg (y x₀) (Fin.succAbove_last_apply t)).trans (hx₀ _)
  have hz := (hA (x := x)).2 fun t => by
    have := hx t
    have := t.isLt
    omega
  have hz₀ := (hA₀ (x := x₀)).2 fun t => by
    have := hx₀ t
    have := t.isLt
    omega
  have hz₁ := (hA₁ (x := x₁)).2 fun t => by
    have := hx₁ t
    have := t.isLt
    omega
  have hz₂ := And.intro ((hA₀ (x := x₂)).2 fun t => by
    have := hx₂ t
    have := t.isLt
    omega) ((hA₁ (x := x₂)).2 fun t => by
    have := hx₂ t
    have := t.isLt
    omega)
  have h₀ : face ((Finset.Icc a d).erase a) ≤
      (face (Finset.Icc a d) : (Δ[m] : SSet.{u}).Subcomplex) :=
    (face_le_face_iff _ _).2 (Finset.erase_subset _ _)
  have h₁ : face ((Finset.Icc a d).erase d) ≤
      (face (Finset.Icc a d) : (Δ[m] : SSet.{u}).Subcomplex) :=
    (face_le_face_iff _ _).2 (Finset.erase_subset _ _)
  have sq : IsHomotopyPullback (coherentNat.res (Subfunctor.homOfLe h₀) H)
      (coherentNat.res (Subfunctor.homOfLe h₁) H)
      (coherentNat.res (Subfunctor.homOfLe (inf_le_left :
        (face ((Finset.Icc a d).erase a) ⊓ face ((Finset.Icc a d).erase d) :
          (Δ[m] : SSet.{u}).Subcomplex) ≤ _)) H)
      (coherentNat.res (Subfunctor.homOfLe inf_le_right) H) := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence
      (key x hx (fun i v hv t => by have := hA.1 hv t; omega) hz)
      (key x₀ hx₀ (fun i v hv t => by have := hA₀.1 hv t; omega) hz₀)
      (key x₁ hx₁ (fun i v hv t => by have := hA₁.1 hv t; omega) hz₁)
      (key (A := face ((Finset.Icc a d).erase a) ⊓ face ((Finset.Icc a d).erase d)) x₂ hx₂
        (fun i v hv t => by have := hA₀.1 hv.1 t; have := hA₁.1 hv.2 t; omega) hz₂)
      ?_ ?_ ?_ ?_ rfl ?_).2 (hZ.isHomotopyPullback_outerFaces n)
    · exact res_elementValue_of_map_eq H h₀ hz _ hz₀ rfl
    · exact res_elementValue_of_map_eq H h₁ hz _ hz₁ rfl
    · exact res_elementValue_of_map_eq H inf_le_left hz₀ _ hz₂ rfl
    · exact res_elementValue_of_map_eq H inf_le_right hz₁ _ hz₂ (ConcreteCategory.congr_hom
        ((Δ[m] : SSet.{u}).δ_comp_δ (Fin.zero_le (Fin.last (n + 1)))) x)
    · exact (SimplicialObject.δ_comp_δ (Canon.InjectiveReplacement.obj H)
        (Fin.zero_le (Fin.last (n + 1)))).symm
  exact ⟨sup_le h₀ h₁, sq.isWeakEquivalence_of_map (coherentNat.isHomotopyPullback_res_sup hK _ _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_id _) rfl rfl rfl rfl⟩

end HigherCat
