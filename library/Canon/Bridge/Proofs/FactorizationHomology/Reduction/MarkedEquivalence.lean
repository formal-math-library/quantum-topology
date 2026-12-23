/-
The endomorphisms of inserted objects, carried to a second category with the same descent.
-/
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointComparison
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointLinear
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointTransformations

/-!
# A second category at a marked point

A category `D` with a loop balanced bifunctor `Q`, a functor from `D` to the category at a marked
point which takes `Q` to the bifunctor there, and the property that an endofunctor of `D` fixing
`Q` is the identity, is equivalent to the category at the marked point.  So the endomorphisms of
the inserted objects agree, as algebras.

## Main results

* `FactorizationHomology.Bridge.exists_equivalence_loopModule`: the equivalence.
* `FactorizationHomology.Bridge.nonempty_algEquiv_end_loopTensor`: the endomorphisms.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open Canon Canon.RightActionEnd

noncomputable section

namespace FactorizationHomology.Bridge

universe w v u u' uE uT

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [Canon.BraidedModuleCategory A M]
  {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)
  (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ P a, IsIso (tau adj P a)]

/-- A naturality square after a functor, followed by one. -/
private theorem square_map {C : Type*} [Category C] {C' : Type*} [Category C'] (Φ : C ⥤ C')
    {X X' Y Y' : C} {Z Z' : C'} {p : X ⟶ X'} {q : X' ⟶ Y'} {r : X ⟶ Y} {s : Y ⟶ Y'}
    {t : Φ.obj Y' ⟶ Z'} {u : Φ.obj Y ⟶ Z} {v : Z ⟶ Z'} (h₁ : p ≫ q = r ≫ s)
    (h₂ : Φ.map s ≫ t = u ≫ v) : Φ.map p ≫ Φ.map q ≫ t = (Φ.map r ≫ u) ≫ v := by
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]

/-- A functor preserving colimits which fixes the inserted objects with their balancing is the
identity. -/
theorem nonempty_iso_id_of_loopTensor (Θ : LoopModule M c μB ⥤ LoopModule M c μB)
    [PreservesColimitsOfSize.{v, v} Θ]
    (ζ : loopTensor adj M c μB hA ⋙ (Functor.whiskeringRight M _ _).obj Θ ≅
      loopTensor adj M c μB hA)
    (hζ : ∀ (P : E) (a : A) (m : M),
      Θ.map (loopShift adj c μB hA P a m).hom ≫ (ζ.hom.app ((act.obj a).obj P)).app m =
        (ζ.hom.app P).app (a ⊙ₗ m) ≫ (loopShift adj c μB hA P a m).hom) :
    Nonempty (Θ ≅ 𝟭 _) := by
  obtain ⟨α, hα⟩ := exists_natTrans_loopTensor adj c μB hA (Φ := Θ) (Φ' := 𝟭 _)
    (fun P => ζ.hom.app P) (fun g m => congr_app (ζ.hom.naturality g) m)
    (fun P a m => hζ P a m)
  obtain ⟨β, hβ⟩ := exists_natTrans_loopTensor adj c μB hA (Φ := 𝟭 _) (Φ' := Θ)
    (fun P => ζ.inv.app P) (fun g m => congr_app (ζ.inv.naturality g) m) fun P a m => by
      let u := (ζ.app P).app (a ⊙ₗ m)
      let u' := (ζ.app ((act.obj a).obj P)).app m
      change (loopShift adj c μB hA P a m).hom ≫ u'.inv = u.inv ≫ Θ.map _
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (hζ P a m).symm
  refine ⟨⟨α, β, loopModule_natTrans_ext adj c μB hA fun m => ?_,
    loopModule_natTrans_ext adj c μB hA fun m => ?_⟩⟩
  · refine (congrArg₂ (· ≫ ·) (hα O m) (hβ O m)).trans ?_
    exact ((ζ.app O).app m).hom_inv_id
  · refine (congrArg₂ (· ≫ ·) (hβ O m) (hα O m)).trans ?_
    exact ((ζ.app O).app m).inv_hom_id

variable [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  [HasCoequalizers E] [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G]
  {L : LoopedAction act} {D : Type uT} [Category.{v} D] [HasCoequalizers D]
  (Q : LoopBalanced M O L D) [PreservesColimitsOfSize.{v, v} (Q.functor.obj O)]
  [∀ m : M, PreservesColimitsOfShape WalkingParallelPair (Q.functor.flip.obj m)]
  (Φ : D ⥤ LoopModule M c μB) [PreservesColimitsOfSize.{v, v} Φ]

/-- The category at a marked point is equivalent to any other category with the same descent, by
the functor given by the loop balanced bifunctor. -/
theorem exists_equivalence_loopModule
    (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
    (e : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ ≅ loopTensor adj M c μB hA)
    (he : ∀ (P : E) (a : A) (m : M),
      Φ.map (Q.shift P a m).hom ≫ (e.hom.app ((act.obj a).obj P)).app m =
        (e.hom.app P).app (a ⊙ₗ m) ≫ (loopShift adj c μB hA P a m).hom)
    (hD : ∀ ζ : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj (Φ ⋙ Q.desc M adj c μB) ≅
        Q.functor,
      (∀ (P : E) (a : A) (m : M),
        (Φ ⋙ Q.desc M adj c μB).map (Q.shift P a m).hom ≫
            (ζ.hom.app ((act.obj a).obj P)).app m =
          (ζ.hom.app P).app (a ⊙ₗ m) ≫ (Q.shift P a m).hom) →
      Nonempty (Φ ⋙ Q.desc M adj c μB ≅ 𝟭 D)) :
    ∃ Ψ : LoopModule M c μB ≌ D, Ψ.functor = Q.desc M adj c μB := by
  let Ψ := Q.desc M adj c μB
  let d : loopTensor adj M c μB hA ⋙ (Functor.whiskeringRight M _ _).obj Ψ ≅ Q.functor :=
    NatIso.ofComponents (fun P => NatIso.ofComponents (Q.descIso adj c μB hA hμ P)
      fun f => Q.descIso_natural_right adj c μB hA hμ P f) fun g => by
        ext m
        exact Q.descIso_natural_left adj c μB hA hμ g m
  let K := loopTensor adj M c μB hA
  let ζ₁ : K ⋙ (Functor.whiskeringRight M _ _).obj (Ψ ⋙ Φ) ≅ K := NatIso.ofComponents
    (fun P => NatIso.ofComponents (fun m => Φ.mapIso ((d.app P).app m) ≪≫ (e.app P).app m)
      fun {m m'} f => by
        have h₁ : Ψ.map ((K.obj P).map f) ≫ (d.hom.app P).app m' =
            (d.hom.app P).app m ≫ (Q.functor.obj P).map f := (d.hom.app P).naturality f
        have h₂ : Φ.map ((Q.functor.obj P).map f) ≫ (e.hom.app P).app m' =
            (e.hom.app P).app m ≫ (K.obj P).map f := (e.hom.app P).naturality f
        exact square_map Φ h₁ h₂)
    fun {P P'} g => by
      refine NatTrans.ext (funext fun m => ?_)
      have h₁ : Ψ.map ((K.map g).app m) ≫ (d.hom.app P').app m =
          (d.hom.app P).app m ≫ (Q.functor.map g).app m := congr_app (d.hom.naturality g) m
      have h₂ : Φ.map ((Q.functor.map g).app m) ≫ (e.hom.app P').app m =
          (e.hom.app P).app m ≫ (K.map g).app m := congr_app (e.hom.naturality g) m
      exact square_map Φ h₁ h₂
  obtain ⟨η⟩ := nonempty_iso_id_of_loopTensor adj c μB hA (Ψ ⋙ Φ) ζ₁ fun P a m => by
    change Φ.map (Ψ.map _) ≫ Φ.map (Q.descIso adj c μB hA hμ _ m).hom ≫ _ =
      (Φ.map (Q.descIso adj c μB hA hμ P _).hom ≫ _) ≫ _
    exact square_map Φ (Q.descIso_shift adj c μB hA hμ P a m) (he P a m)
  let ζ₂ : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj (Φ ⋙ Ψ) ≅ Q.functor :=
    NatIso.ofComponents
    (fun P => NatIso.ofComponents (fun m => Ψ.mapIso ((e.app P).app m) ≪≫ (d.app P).app m)
      fun {m m'} f => by
        have h₁ : Φ.map ((Q.functor.obj P).map f) ≫ (e.hom.app P).app m' =
            (e.hom.app P).app m ≫ (K.obj P).map f := (e.hom.app P).naturality f
        have h₂ : Ψ.map ((K.obj P).map f) ≫ (d.hom.app P).app m' =
            (d.hom.app P).app m ≫ (Q.functor.obj P).map f := (d.hom.app P).naturality f
        exact square_map Ψ h₁ h₂)
    fun {P P'} g => by
      refine NatTrans.ext (funext fun m => ?_)
      have h₁ : Φ.map ((Q.functor.map g).app m) ≫ (e.hom.app P').app m =
          (e.hom.app P).app m ≫ (K.map g).app m := congr_app (e.hom.naturality g) m
      have h₂ : Ψ.map ((K.map g).app m) ≫ (d.hom.app P').app m =
          (d.hom.app P).app m ≫ (Q.functor.map g).app m := congr_app (d.hom.naturality g) m
      exact square_map Ψ h₁ h₂
  obtain ⟨ε⟩ := hD ζ₂ fun P a m => by
    change Ψ.map (Φ.map _) ≫ Ψ.map ((e.hom.app _).app m) ≫ _ =
      (Ψ.map ((e.hom.app P).app _) ≫ _) ≫ _
    exact square_map Ψ (he P a m) (Q.descIso_shift adj c μB hA hμ P a m)
  exact ⟨CategoryTheory.Equivalence.mk Ψ Φ η.symm ε, rfl⟩

/-- The endomorphisms of an inserted object in another category with the same descent are those
at a marked point, as algebras. -/
theorem nonempty_algEquiv_end_loopTensor [Preadditive A] [Linear k A] [Preadditive M] [Linear k M]
    [∀ X : A, (actionLeft M X).Additive] [∀ X : A, (actionLeft M X).Linear k]
    [Preadditive D] [Linear k D] [(Q.functor.obj O).Additive] [(Q.functor.obj O).Linear k]
    [Φ.Additive] [Φ.Linear k]
    (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))
    (e : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Φ ≅ loopTensor adj M c μB hA)
    (he : ∀ (P : E) (a : A) (m : M),
      Φ.map (Q.shift P a m).hom ≫ (e.hom.app ((act.obj a).obj P)).app m =
        (e.hom.app P).app (a ⊙ₗ m) ≫ (loopShift adj c μB hA P a m).hom)
    (hD : ∀ Θ : D ⥤ D, IsCocontinuousLinear k Θ →
      ∀ ζ : Q.functor ⋙ (Functor.whiskeringRight M _ _).obj Θ ≅ Q.functor,
      (∀ (P : E) (a : A) (m : M),
        Θ.map (Q.shift P a m).hom ≫ (ζ.hom.app ((act.obj a).obj P)).app m =
          (ζ.hom.app P).app (a ⊙ₗ m) ≫ (Q.shift P a m).hom) →
      Nonempty (Θ ≅ 𝟭 D)) (P : E) (N : M) :
    Nonempty (End (((loopTensor adj M c μB hA).obj P).obj N) ≃ₐ[k]
      End ((Q.functor.obj P).obj N)) := by
  have : (Q.desc M adj c μB).Additive := LoopBalanced.desc_additive adj c μB Q
  have : (Q.desc M adj c μB).Linear k := LoopBalanced.desc_linear adj c μB Q
  obtain ⟨Ψ, hΨ⟩ := exists_equivalence_loopModule adj c μB hA Q Φ hμ e he
    (hD _ ⟨inferInstance, inferInstance, inferInstance⟩)
  have : (Q.desc M adj c μB).IsEquivalence := hΨ ▸ Ψ.isEquivalence_functor
  let F := Functor.FullyFaithful.ofFullyFaithful (Q.desc M adj c μB)
  let g : End (((loopTensor adj M c μB hA).obj P).obj N) ≃*
      End ((Q.functor.obj P).obj N) :=
    (F.mulEquivEnd _).trans (Iso.conj (Q.descIso adj c μB hA hμ P N))
  exact ⟨AlgEquiv.ofLinearEquiv
    { toFun := g
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv
      map_add' := fun f h => by
        change _ ≫ (Q.desc M adj c μB).map _ ≫ _ =
          _ ≫ (Q.desc M adj c μB).map f ≫ _ + _ ≫ (Q.desc M adj c μB).map h ≫ _
        refine (congrArg (_ ≫ · ≫ _) (Q.desc M adj c μB).map_add).trans ?_
        rw [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f => by
        change _ ≫ (Q.desc M adj c μB).map _ ≫ _ = r • (_ ≫ (Q.desc M adj c μB).map f ≫ _)
        refine (congrArg (_ ≫ · ≫ _) ((Q.desc M adj c μB).map_smul r f)).trans ?_
        rw [Linear.smul_comp, Linear.comp_smul] }
    g.map_one g.map_mul⟩

end FactorizationHomology.Bridge

end
