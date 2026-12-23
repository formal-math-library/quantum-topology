/-
A Deligne–Kelly product is a universal 1-cell between families of finitely cocomplete linear
categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.TensorCat.DeligneKelly

/-!
# Deligne–Kelly products as universal 1-cells

Let `T` be a functor of two variables that exhibits `P` as a Deligne–Kelly product of `A` and `B`.
It is a 1-cell from the family of the two categories `A` and `B` to `P`, and every 1-cell from this
family to a category `D` that uses both variables factors through it, up to isomorphism, in
essentially one way.

## Main results

* `RexOp.Hom.existsUnique_iso_toBifunctor`: the isomorphisms between two 1-cells are those between
  their functors of two variables.
* `RexOp.exists_ofBifunctor_comp_iso`, `RexOp.existsUnique_ofBifunctor_whiskerLeftIso_eq`: the
  universal property.
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation.RexOp

variable {k : Type w} [CommRing k] {A B P D : RexCat.{w, w, w + 1} k}

/-- Every isomorphism between the functors of two variables of two 1-cells with the same index map
comes from exactly one isomorphism of the 1-cells. -/
theorem Hom.existsUnique_iso_toBifunctor {f g : pair A B ⟶ one D} (h : f.index = g.index)
    (e : toBifunctor f ≅ toBifunctor g) :
    ∃! η : f ≅ g, ∀ (a : A) (b : B),
      η.hom.natTrans.app ((pairFunctor A B).obj (a, b)) (0 : Fin 1) = (e.hom.app a).app b := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_toBifunctor h e.hom
  obtain ⟨η', hη', -⟩ := existsUnique_toBifunctor h.symm e.inv
  have h₁ : η ≫ η' = 𝟙 f := by
    refine (existsUnique_toBifunctor rfl (𝟙 (toBifunctor f))).unique (fun a b => ?_) fun a b => rfl
    change η.natTrans.app _ _ ≫ η'.natTrans.app _ _ = _
    rw [hη, hη']
    exact NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id a) b
  have h₂ : η' ≫ η = 𝟙 g := by
    refine (existsUnique_toBifunctor rfl (𝟙 (toBifunctor g))).unique (fun a b => ?_) fun a b => rfl
    change η'.natTrans.app _ _ ≫ η.natTrans.app _ _ = _
    rw [hη, hη']
    exact NatTrans.congr_app (NatTrans.congr_app e.inv_hom_id a) b
  exact ⟨⟨η, η', h₁, h₂⟩, hη, fun θ hθ => Iso.ext (huniq _ hθ)⟩

/-- Every isomorphism between the functors of two 1-cells between one-member families with the same
index map comes from exactly one isomorphism of the 1-cells. -/
theorem Hom.existsUnique_iso_toFunctor {f g : one A ⟶ one D} (h : f.index = g.index)
    (e : toFunctor f ≅ toFunctor g) :
    ∃! η : f ≅ g, ∀ a : A, η.hom.natTrans.app (fun _ => a) (0 : Fin 1) = e.hom.app a := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_toFunctor h e.hom
  obtain ⟨η', hη', -⟩ := existsUnique_toFunctor h.symm e.inv
  have h₁ : η ≫ η' = 𝟙 f := by
    refine (existsUnique_toFunctor rfl (𝟙 (toFunctor f))).unique (fun a => ?_) fun a => rfl
    change η.natTrans.app _ _ ≫ η'.natTrans.app _ _ = _
    rw [hη, hη']
    exact NatTrans.congr_app e.hom_inv_id a
  have h₂ : η' ≫ η = 𝟙 g := by
    refine (existsUnique_toFunctor rfl (𝟙 (toFunctor g))).unique (fun a => ?_) fun a => rfl
    change η'.natTrans.app _ _ ≫ η.natTrans.app _ _ = _
    rw [hη, hη']
    exact NatTrans.congr_app e.inv_hom_id a
  exact ⟨⟨η, η', h₁, h₂⟩, hη, fun θ hθ => Iso.ext (huniq _ hθ)⟩

variable {T : A ⥤ B ⥤ P} (hT : TensorCat.IsDeligneKellyProduct k T)
include hT

/-- Every 1-cell from the family of two categories `A` and `B` to a category `D` that sends both
indices to the index of `D` is, up to isomorphism, the composite of the universal functor of a
Deligne–Kelly product `P` of `A` and `B` with a right exact linear functor from `P` to `D`. -/
theorem exists_ofBifunctor_comp_iso (g : pair A B ⟶ one D)
    (hg : ∀ i, g.index i = some (0 : Fin 1)) :
    ∃ h : one P ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (Hom.ofBifunctor T hT.rexBifunctor ≫ h ≅ g) := by
  have := hT.isEquivalence D
  let Φ := (TensorCat.restrictRex k D T hT.rexBifunctor).core
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := Φ)
    ⟨⟨Hom.toBifunctor g, Hom.rexBifunctors_toBifunctor g hg⟩⟩
  refine ⟨Hom.ofFunctor X.of.obj X.of.property, rfl, ?_⟩
  have e' : T ⋙ (Functor.whiskeringRight B P D).obj X.of.obj ≅ Hom.toBifunctor g :=
    (TensorCat.rexBifunctors k A B D).ι.mapIso ((Core.inclusion _).mapIso e)
  have hi : (Hom.ofBifunctor T hT.rexBifunctor ≫ Hom.ofFunctor X.of.obj X.of.property).index =
      g.index := funext fun i => (hg i).symm
  obtain ⟨η, -⟩ := Hom.existsUnique_iso_toBifunctor hi
    (Functor.isoWhiskerRight (Hom.toBifunctorOfBifunctorIso T hT.rexBifunctor)
      ((Functor.whiskeringRight B P D).obj X.of.obj) ≪≫ e')
  exact ⟨η⟩

/-- An isomorphism between right exact linear functors out of a Deligne–Kelly product is determined
by its components at the values of the universal functor, and every natural family of isomorphisms
there comes from one. -/
theorem existsUnique_iso_app_eq {G G' : P ⥤ D} (hG : TensorCat.rexFunctors k P D G)
    (hG' : TensorCat.rexFunctors k P D G')
    (β : T ⋙ (Functor.whiskeringRight B P D).obj G ≅ T ⋙ (Functor.whiskeringRight B P D).obj G') :
    ∃! θ : G ≅ G', ∀ (a : A) (b : B), θ.hom.app ((T.obj a).obj b) = (β.hom.app a).app b := by
  have := hT.isEquivalence D
  let Φ := (TensorCat.restrictRex k D T hT.rexBifunctor).core
  let X : Core (TensorCat.rexFunctors k P D).FullSubcategory := ⟨⟨G, hG⟩⟩
  let X' : Core (TensorCat.rexFunctors k P D).FullSubcategory := ⟨⟨G', hG'⟩⟩
  let b : Φ.obj X ⟶ Φ.obj X' := ⟨ObjectProperty.isoMk _ β⟩
  have hb : ((Φ.map (Φ.preimage b)).iso.hom).hom = β.hom := by
    rw [Φ.map_preimage]
    rfl
  refine ⟨(TensorCat.rexFunctors k P D).ι.mapIso (Φ.preimage b).iso, fun a c =>
    NatTrans.congr_app (NatTrans.congr_app hb a) c, fun θ hθ => ?_⟩
  let t : X ⟶ X' := ⟨ObjectProperty.isoMk _ θ⟩
  have e : t = Φ.preimage b := Φ.map_injective (Core.hom_ext (ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun a => NatTrans.ext (funext fun c => (hθ a c).trans
      (NatTrans.congr_app (NatTrans.congr_app hb a) c).symm)))))
  exact Iso.ext (congrArg (fun t : X ⟶ X' => t.iso.hom.hom) e)

/-- Every isomorphism between the composites of the universal functor of a Deligne–Kelly product `P`
with two right exact linear functors from `P` to `D` comes from exactly one isomorphism of these
functors. -/
theorem existsUnique_ofBifunctor_whiskerLeftIso_eq (h h' : one P ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : Hom.ofBifunctor T hT.rexBifunctor ≫ h ≅ Hom.ofBifunctor T hT.rexBifunctor ≫ h') :
    ∃! θ : h ≅ h', Bicategory.whiskerLeftIso (Hom.ofBifunctor T hT.rexBifunctor) θ = β := by
  have hi : h.index = h'.index := funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact hh.trans hh'.symm
  let u := Hom.ofBifunctor T hT.rexBifunctor
  let κ (h : one P ⟶ one D) : Hom.toBifunctor (u ≫ h) ≅
      T ⋙ (Functor.whiskeringRight B P D).obj (Hom.toFunctor h) :=
    Functor.isoWhiskerRight (Hom.toBifunctorOfBifunctorIso T hT.rexBifunctor)
      ((Functor.whiskeringRight B P D).obj (Hom.toFunctor h))
  let β₁ : (u ≫ h).functor ≅ (u ≫ h').functor :=
    ⟨β.hom.natTrans, β.inv.natTrans, congrArg Hom₂.natTrans β.hom_inv_id,
      congrArg Hom₂.natTrans β.inv_hom_id⟩
  let β₂ : Hom.toBifunctor (u ≫ h) ≅ Hom.toBifunctor (u ≫ h') :=
    Functor.curry.mapIso (Functor.isoWhiskerLeft (Hom.pairFunctor A B)
      (Functor.isoWhiskerRight β₁ (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0)))
  have hβ : ∀ (a : A) (b : B), (((κ h).symm ≪≫ β₂ ≪≫ κ h').hom.app a).app b =
      β.hom.natTrans.app ((Hom.pairFunctor A B).obj (a, b)) (0 : Fin 1) := fun a b => by
    change (Hom.toFunctor h).map (𝟙 _) ≫ β.hom.natTrans.app _ _ ≫ (Hom.toFunctor h').map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨θ₀, hθ₀, huniq⟩ := existsUnique_iso_app_eq hT (Hom.rexFunctors_toFunctor h hh)
    (Hom.rexFunctors_toFunctor h' hh') ((κ h).symm ≪≫ β₂ ≪≫ κ h')
  obtain ⟨θ, hθ, huniq'⟩ := Hom.existsUnique_iso_toFunctor hi θ₀
  refine ⟨θ, ?_, fun θ' h'' => huniq' θ' ?_⟩
  · refine Iso.ext ((Hom.existsUnique_toBifunctor β.hom.2 β₂.hom).unique (fun a b => ?_)
      fun a b => rfl)
    exact (hθ _).trans ((hθ₀ a b).trans (hβ a b))
  · let θ₁ : Hom.toFunctor h ≅ Hom.toFunctor h' :=
      Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 (P : Type (w + 1)))
        (Functor.isoWhiskerRight ⟨θ'.hom.natTrans, θ'.inv.natTrans,
          congrArg Hom₂.natTrans θ'.hom_inv_id, congrArg Hom₂.natTrans θ'.inv_hom_id⟩
            (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0))
    have e : θ₁ = θ₀ := huniq θ₁ fun a b => by
      rw [hβ, ← h'']
      rfl
    exact fun p => congrArg (fun t : Hom.toFunctor h ≅ Hom.toFunctor h' => t.hom.app p) e

end ComparisonTheorems.TCPresentation.RexOp
