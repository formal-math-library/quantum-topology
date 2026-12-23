/-
Homotopy categories of Segal spaces and of families of them.
-/
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Homotopy categories of families of Segal spaces

A Dwyer–Kan equivalence of Segal spaces is an equivalence of homotopy categories. If its target is a
finite product, the homotopy category is the product of those of the factors.

## Main results

* `FurtherProofs.CatC.isEquivalence_hoCat_map`
* `FurtherProofs.CatC.isEquivalence_pi'_hoCat_map`
* `FurtherProofs.CatC.isEquivalence_pi'_of_comp_eq`, `bijective_map_iff`: families of functors
  compared along others.
-/

open CategoryTheory Limits HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace

universe u

namespace FurtherProofs.CatC

section HoCat

variable {A P : NUpleSimplicialSpace.{u} 1} {ι : Type} {B : ι → NUpleSimplicialSpace.{u} 1}

/-- Maps of Segal spaces that are jointly bijective on the components of the spaces of arrows are
jointly full and faithful on homotopy categories. -/
theorem full_and_faithful_pi'_hoCat_map (γ : ∀ i, A ⟶ B i) (hA : IsSegalSpace A.zeroSlice)
    (hB : ∀ i, IsSegalSpace (B i).zeroSlice)
    (h : ∀ x y : A.Obj, Function.Bijective
      fun (c : SSet.π₀ ((A.homSpace x y).obj (op (zeroIndex 0)))) i =>
        SSet.mapπ₀ ((homSpaceMap (γ i) x y).app (op (zeroIndex 0))) c) :
    (Functor.pi' fun i => hoCat.map (γ i)).Full ∧
      (Functor.pi' fun i => hoCat.map (γ i)).Faithful := by
  refine ⟨⟨fun {p q} φ => ?_⟩, ⟨fun {p q} g₁ g₂ hg => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    choose c hc using fun i => hoCat.exists_homMk_eq (hB i) (x := objMap (γ i) x)
      (y := objMap (γ i) y) (φ i)
    obtain ⟨u, hu⟩ := (h x y).2 fun i => SSet.π₀.mk (c i)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    have key (i : ι) : (hoCat.map (γ i)).map (hoCat.homMk a) = φ i := by
      have e := congrFun hu i
      rw [← hc i, hoCat.map_map_homMk]
      exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans e))
    exact ⟨hoCat.homMk a, funext key⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hA g₁
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hA g₂
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((h x y).1 (funext fun i => ?_)))
    exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (hB i)
      ((hoCat.map_map_homMk (γ i) a).symm.trans
        ((congrFun hg i).trans (hoCat.map_map_homMk (γ i) b)))).trans (SSet.mapπ₀_mk _ _).symm)

/-- A map of Segal spaces that is an equivalence of the spaces of arrows is full and faithful on
homotopy categories. -/
theorem full_and_faithful_hoCat_map (f : A ⟶ P) (hA : IsSegalSpace A.zeroSlice)
    (hP : IsSegalSpace P.zeroSlice)
    (h : ∀ x y, IsWeakEquivalence ((homSpaceMap f x y).app (op (zeroIndex 0)))) :
    (hoCat.map f).Full ∧ (hoCat.map f).Faithful := by
  obtain ⟨h₁, h₂⟩ := full_and_faithful_pi'_hoCat_map (fun _ : Unit => f) hA (fun _ => hP)
    fun x y => ⟨fun c c' e => (h x y).bijective_mapπ₀.1 (congrFun e ()), fun v =>
      ((h x y).bijective_mapπ₀.2 (v ())).imp fun _ e => funext fun _ => e⟩
  refine ⟨⟨fun φ => ?_⟩, ⟨fun {p q} g₁ g₂ hg => h₂.map_injective (funext fun _ => hg)⟩⟩
  obtain ⟨g, hg⟩ := h₁.map_surjective fun _ => φ
  exact ⟨g, congrFun hg ()⟩

/-- Dwyer–Kan equivalences of Segal spaces are equivalences of homotopy categories. -/
theorem isEquivalence_hoCat_map {f : A ⟶ P} (hf : IsDwyerKanEquivalence f)
    (hA : IsSegalSpace A.zeroSlice) (hP : IsSegalSpace P.zeroSlice) :
    (hoCat.map f).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_hoCat_map f hA hP hf.2
  refine { essSurj := ⟨fun c => ?_⟩ }
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 c
  obtain ⟨x, hx⟩ := hf.1 y
  exact ⟨hoCat.mk x, hoCat.nonempty_iso_of_isEquivalentObj hx⟩

/-- A Dwyer–Kan equivalence to a finite product of Segal spaces gives an equivalence with the
product of the homotopy categories. -/
theorem isEquivalence_pi'_hoCat_map [Finite ι] {f : A ⟶ P} (hf : IsDwyerKanEquivalence f)
    (γ : ∀ i, P ⟶ B i) (kP : ∀ K, SSet.KanComplex (P.obj K))
    (kB : ∀ i K, SSet.KanComplex ((B i).obj K))
    (h : ∀ K, IsWeakEquivalence (Pi.lift fun i => (γ i).app K)) (hA : IsSegalSpace A.zeroSlice)
    (hB : ∀ i, IsSegalSpace (B i).zeroSlice) :
    (Functor.pi' fun i => hoCat.map (f ≫ γ i)).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_pi'_hoCat_map (fun i => f ≫ γ i) hA hB fun x y => by
    have h₁ := bijective_π₀_of_pi_lift _ (isWeakEquivalence_pi_lift_homSpaceMapOfEq_app γ
      (x := objMap f x) (x' := objMap f y) (fun _ => rfl) (fun _ => rfl) kP kB h (op (zeroIndex 0)))
    refine (congrArg Function.Bijective (funext fun c => funext fun i => ?_)).mpr
      (h₁.comp (hf.2 x y).bijective_mapπ₀)
    rw [homSpaceMap_comp]
    exact SSet.mapπ₀_comp_apply _ _ _
  refine { essSurj := ⟨fun v => ?_⟩ }
  obtain ⟨c, hc⟩ := (bijective_π₀_of_pi_lift (fun i => (γ i).app (op (zeroIndex 1))) (h _)).2
    fun i => SSet.π₀.mk (v i).as
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, hx⟩ := hf.1 y
  obtain ⟨e'⟩ := hoCat.nonempty_iso_of_isEquivalentObj hx
  refine ⟨hoCat.mk x, ⟨Pi.isoMk fun i => Classical.choice ?_⟩⟩
  have := kB i (op (zeroIndex 1))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((SSet.mapπ₀_mk _ _).symm.trans (congrFun hc i))
  obtain ⟨e⟩ := hoCat.nonempty_iso_of_edge e
  exact ⟨(hoCat.map (γ i)).mapIso e' ≪≫ e⟩

end HoCat

/-- A family of functors that becomes an equivalence to the product after equivalences is one. -/
theorem isEquivalence_pi'_of_comp_eq {ι : Type*} {A A' : Type*} [Category* A] [Category* A']
    {C D : ι → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)] {V : ∀ i, A ⥤ C i}
    {W : ∀ i, A' ⥤ D i} {E : A ⥤ A'} {F : ∀ i, C i ⥤ D i} (h : ∀ i, V i ⋙ F i = E ⋙ W i)
    (hE : E.IsEquivalence) (hF : ∀ i, (F i).IsEquivalence) (hW : (Functor.pi' W).IsEquivalence) :
    (Functor.pi' V).IsEquivalence := by
  have : (Functor.pi' V ⋙ Functor.pi F).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := E ⋙ Functor.pi' W) (NatIso.pi' fun i => eqToIso (h i).symm)
  exact Functor.isEquivalence_of_comp_right _ (Functor.pi F)

/-- Families of maps compare along full and faithful functors. -/
theorem bijective_map_iff {ι : Type*} {A B : Type*} [Category* A] [Category* B]
    {C D : ι → Type*} [∀ i, Category* (C i)] [∀ i, Category* (D i)] {E : A ⥤ B}
    {P : ∀ i, A ⥤ C i} {R : ∀ i, B ⥤ D i} {F : ∀ i, C i ⥤ D i} (h : ∀ i, P i ⋙ F i = E ⋙ R i)
    (hE : E.Full ∧ E.Faithful) (hF : ∀ i, (F i).Full ∧ (F i).Faithful) (a a' : A) :
    Function.Bijective (fun (v : a ⟶ a') i => (P i).map v) ↔
      Function.Bijective fun (v : E.obj a ⟶ E.obj a') i => (R i).map v := by
  have h₁ := (Function.Bijective.piMap fun i => (⟨(hF i).2.map_injective, (hF i).1.map_surjective⟩ :
    Function.Bijective ((F i).map (X := (P i).obj a) (Y := (P i).obj a')))).of_comp_iff'
      fun v i => (P i).map v
  have h₂ := Function.Bijective.of_comp_iff (fun v i => (R i).map v) (⟨hE.2.map_injective,
    hE.1.map_surjective⟩ : Function.Bijective (E.map (X := a) (Y := a')))
  refine h₁.symm.trans (Eq.to_iff ?_ |>.trans h₂)
  exact congrArg (fun Q : ∀ i, A ⥤ D i => Function.Bijective fun (v : a ⟶ a') i => (Q i).map v)
    (funext h)

end FurtherProofs.CatC
