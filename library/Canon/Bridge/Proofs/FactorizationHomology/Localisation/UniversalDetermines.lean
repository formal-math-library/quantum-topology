/-
A universal cocone determines the maps between cocontinuous linear functors out of its vertex.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Determines
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Maps out of a universal cocone

Universality gives the isomorphisms of two functors out of the vertex from those of the composed
cocones.  A map of two functors is an entry of a triangular automorphism of their sum, so the
maps are given in the same way.

* `DiskFunctor.LinearStructure.determines_of_existsUnique_iso`: the maps from the automorphisms of
  the sum.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

open PrTensor

universe w

variable {k : Type w} [CommRing k]

section Sum

variable {A : Type (w + 1)} [Category.{w} A] {E : Type (w + 1)} [Category.{w} E] [Preadditive E]
  [HasBinaryBiproducts E]

/-- The sum of two functors, object by object. -/
abbrev biprodFunctor (Φ Φ' : A ⥤ E) : A ⥤ E where
  obj x := Φ.obj x ⊞ Φ'.obj x
  map f := biprod.map (Φ.map f) (Φ'.map f)

variable {Φ Φ' : A ⥤ E}

/-- The triangular automorphism of a sum with the given entry. -/
def shearIso {X Y : E} (u : X ⟶ Y) : X ⊞ Y ≅ X ⊞ Y where
  hom := 𝟙 _ + biprod.fst ≫ u ≫ biprod.inr
  inv := 𝟙 _ - biprod.fst ≫ u ≫ biprod.inr
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Two functors at an object, as a diagram. -/
def flipPairIso (x : A) : (pair Φ Φ').flip.obj x ≅ pair (Φ.obj x) (Φ'.obj x) :=
  mapPairIso (Iso.refl _) (Iso.refl _)

/-- The sum of two functors that preserve colimits preserves them. -/
theorem preservesColimits_biprodFunctor [PreservesColimitsOfSize.{w, w} Φ]
    [PreservesColimitsOfSize.{w, w} Φ'] [HasColimitsOfShape (Discrete WalkingPair) E] :
    PreservesColimitsOfSize.{w, w} (biprodFunctor Φ Φ') := by
  let F : A ⥤ Discrete WalkingPair ⥤ E := (pair Φ Φ').flip
  have : PreservesColimitsOfSize.{w, w} F := preservesColimits_of_evaluation _ fun j => by
    obtain ⟨_ | _⟩ := j
    · exact preservesColimits_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) : Φ ≅ _)
    · exact preservesColimits_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) : Φ' ≅ _)
  have : PreservesColimitsOfSize.{w, w} (colim : (Discrete WalkingPair ⥤ E) ⥤ E) :=
    colimConstAdj.leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso (NatIso.ofComponents (fun x =>
      HasColimit.isoOfNatIso (flipPairIso x) ≪≫ (biprod.isoCoprod _ _).symm)
    (fun {x y} f => colimit.hom_ext fun j => by
      obtain ⟨_ | _⟩ := j <;> simp [F, flipPairIso] <;>
        erw [ι_colimMap_assoc, HasColimit.isoOfNatIso_ι_hom_assoc,
          HasColimit.isoOfNatIso_ι_hom_assoc] <;> simp [mapPairIso] <;>
        first | erw [coprod.inl_desc, coprod.inl_desc] | erw [coprod.inr_desc, coprod.inr_desc]) :
    F ⋙ colim ≅ biprodFunctor Φ Φ')

end Sum

namespace LinearStructure

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}
  {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k} {M : C}
  {A : Type (w + 1)} [Category.{w} A] {G : F.PathCocone M A}

/-- The triangular automorphism of the cocone composed with a sum. -/
def shearCocone (S : F.ShrinkSystem M) {E : Type (w + 1)} [Category.{w} E] [Preadditive E]
    [HasBinaryBiproducts E] (Φ Φ' : A ⥤ E)
    (u : (G.postcomp Φ).cocone ⟶ (G.postcomp Φ').cocone) :
    G.postcomp (biprodFunctor Φ Φ') ≅ G.postcomp (biprodFunctor Φ Φ') :=
  let s X f : (G.postcomp (biprodFunctor Φ Φ')).cocone.leg X f ≅
      (G.postcomp (biprodFunctor Φ Φ')).cocone.leg X f :=
    NatIso.ofComponents (fun x => shearIso ((u.app X f).app x)) fun {x y} a => by
      have h := (u.app X f).naturality a
      simp [PathCocone.postcomp, PathCocone.postcompCocone] at h
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [PathCocone.postcomp, PathCocone.postcompCocone, shearIso, Preadditive.add_comp,
          Preadditive.comp_add, h]
  have comm : ∀ {X X' : {X : C // P X}} (a : X.1 ⟶ X'.1) (f' : X'.1 ⟶ M) (f : X.1 ⟶ M)
      (w : a ≫ f' = f), (s X f).hom ≫
        ((G.postcomp (biprodFunctor Φ Φ')).cocone.cell a f' f w).hom =
      ((G.postcomp (biprodFunctor Φ Φ')).cocone.cell a f' f w).hom ≫
        Functor.whiskerLeft ((F.map X X').obj ⟨a⟩) (s X' f').hom :=
    fun {X X'} a f' f w => NatTrans.ext (funext fun x => by
      have h := NatTrans.congr_app (u.comm a f' f w) x
      simp [PathCocone.postcomp, PathCocone.postcompCocone] at h
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
        simp [s, PathCocone.postcomp, PathCocone.postcompCocone, shearIso, Preadditive.add_comp,
          Preadditive.comp_add, h])
  PathCocone.isoMk s comm fun X {_ _} γ =>
    S.move_comp_app (⟨fun X f => (s X f).hom, comm⟩ :
      (G.postcomp (biprodFunctor Φ Φ')).cocone ⟶ (G.postcomp (biprodFunctor Φ Φ')).cocone)
      (G.postcomp (biprodFunctor Φ Φ')).action (G.postcomp (biprodFunctor Φ Φ')).action X γ

/-- A cocone determines the maps of two functors when each automorphism of it followed by their sum
comes from exactly one automorphism of the sum. -/
theorem determines_of_existsUnique_iso (S : F.ShrinkSystem M) {E : Type (w + 1)} [Category.{w} E]
    [Preadditive E] [HasBinaryBiproducts E] (Φ Φ' : A ⥤ E)
    (h : ∀ e : G.postcomp (biprodFunctor Φ Φ') ≅ G.postcomp (biprodFunctor Φ Φ'),
      ∃! θ : biprodFunctor Φ Φ' ≅ biprodFunctor Φ Φ',
        ∀ X f x, θ.hom.app ((G.cocone.leg X f).obj x) = (e.hom.hom.app X f).app x) :
    G.Determines Φ Φ' := fun u => by
  obtain ⟨θ, hθ, hu⟩ := h (shearCocone S Φ Φ' u)
  refine ⟨{ app := fun x => biprod.inl ≫ θ.hom.app x ≫ biprod.snd
            naturality := fun x y f => natural Φ Φ' θ f }, fun X f x => ?_, fun η hη => ?_⟩
  · have h := congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) (hθ X f x)
    refine h.trans ?_
    change biprod.inl ≫ (shearIso _).hom ≫ biprod.snd = _
    simp [shearIso]
    erw [Category.assoc, biprod.inr_snd, Category.comp_id]
  · let σ : biprodFunctor Φ Φ' ≅ biprodFunctor Φ Φ' :=
      NatIso.ofComponents (fun x => shearIso (η.app x)) fun f => by
        ext <;> simp [shearIso, Preadditive.add_comp, Preadditive.comp_add]
    have hσ : σ = θ := hu σ fun X f x => by
      simp [σ, hη]
      rfl
    refine NatTrans.ext (funext fun x => ?_)
    refine Eq.trans ?_ (congrArg (fun t => biprod.inl ≫ t.hom.app x ≫ biprod.snd) hσ)
    simp [σ, shearIso, Preadditive.add_comp, Preadditive.comp_add]
where
  natural {A : Type (w + 1)} [Category.{w} A] {E : Type (w + 1)} [Category.{w} E] [Preadditive E]
      [HasBinaryBiproducts E] (Φ Φ' : A ⥤ E) (θ : biprodFunctor Φ Φ' ≅ biprodFunctor Φ Φ')
      {x y : A} (f : x ⟶ y) :
      Φ.map f ≫ biprod.inl ≫ θ.hom.app y ≫ biprod.snd =
        (biprod.inl ≫ θ.hom.app x ≫ biprod.snd) ≫ Φ'.map f := by
    have h := congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) (θ.hom.naturality f)
    simpa using h

/-- A presentable category has binary biproducts. -/
theorem hasBinaryBiproducts (E : Canon.PresentableLinearCategory.{w, w, w + 1} k) :
    HasBinaryBiproducts E.carrier := by
  have := E.isLocallyPresentable
  have : HasColimitsOfSize.{w, w} E.carrier :=
    Canon.hasColimitsOfSize_of_isLocallyPresentable.{w, w + 1} E.carrier
  have : HasColimitsOfShape (Discrete WalkingPair) E.carrier :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  exact HasBinaryBiproducts.of_hasBinaryCoproducts

/-- The sum of two cocontinuous linear functors is cocontinuous and linear. -/
theorem isCocontinuousLinear_biprodFunctor [Preadditive A] [Linear k A]
    (E : Canon.PresentableLinearCategory.{w, w, w + 1} k) [HasBinaryBiproducts E.carrier]
    {Φ Φ' : A ⥤ E.carrier} (h : Canon.IsCocontinuousLinear k Φ)
    (h' : Canon.IsCocontinuousLinear k Φ') :
    Canon.IsCocontinuousLinear k (biprodFunctor Φ Φ') := by
  have := E.isLocallyPresentable
  have : HasColimitsOfSize.{w, w} E.carrier :=
    Canon.hasColimitsOfSize_of_isLocallyPresentable.{w, w + 1} E.carrier
  have : HasColimitsOfShape (Discrete WalkingPair) E.carrier :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, _⟩ := h'
  have : (biprodFunctor Φ Φ').Additive :=
    ⟨fun {x y f g} => by ext <;> simp⟩
  exact ⟨inferInstance, ⟨fun {x y} f r => by ext <;> simp⟩, preservesColimits_biprodFunctor⟩

end LinearStructure

end FactorizationHomology.Bridge.DiskFunctor

end
