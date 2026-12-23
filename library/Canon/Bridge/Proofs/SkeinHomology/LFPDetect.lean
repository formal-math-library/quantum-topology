/-
Morphisms of families with universal coordinates out of locally finitely presentable categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.UniversalHom
import Canon.Bridge.Proofs.SkeinHomology.LFPProducts
import Canon.Lemmas.PrOperad.Inert
import Canon.Lemmas.PrOperad.LFP

/-!
# Compactness after a morphism with universal coordinates

A morphism with universal coordinates out of a family of locally finitely presentable categories
has locally finitely presentable targets and preserves compact objects, and a morphism after it
preserves compact objects as soon as the composite does.

## Main results

* `FactorizationHomology.Bridge.IsUniversalHom.isCompact`: targets and compactness.
* `FactorizationHomology.Bridge.IsUniversalHom.isCompact_of_comp`: detection.
-/

universe w

open CategoryTheory CategoryTheory.Limits Opposite PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {k : Type w} [CommRing k]

/-- A locally finitely presentable category has a compact object: its initial one. -/
theorem exists_isFinitelyPresentable (C : Type (w + 1)) [Category.{w} C]
    [IsLocallyFinitelyPresentable.{w} C] : ∃ x : C, IsFinitelyPresentable.{w} x := by
  refine ⟨colimit (Functor.empty.{0} C), ?_⟩
  have hK : HasCardinalLT (Arrow (Discrete PEmpty.{1})) Cardinal.aleph0.{w} := by
    have : IsEmpty (Arrow (Discrete PEmpty.{1})) := ⟨fun f => f.left.as.elim⟩
    exact (hasCardinalLT_aleph0_iff _).2 inferInstance
  have : ∀ j : Discrete PEmpty.{1},
      IsCardinalPresentable ((Functor.empty.{0} C).obj j) Cardinal.aleph0.{w} :=
    fun j => j.as.elim
  exact isCardinalPresentable_of_isColimit' _ (colimit.isColimit _) Cardinal.aleph0 hK

namespace IsUniversalHom

variable {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y}

/-- A morphism with universal coordinates out of locally finitely presentable categories has
such targets and preserves compact objects. -/
theorem isCompact (hf : IsUniversalHom f) (hX : ∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i)) :
    (∀ j, IsLocallyFinitelyPresentable.{w} (Y.cat j)) ∧ Hom.IsCompact f := by
  refine ⟨fun j => ?_, fun x hx j => ?_⟩
  · obtain ⟨T, hT, -⟩ := hf j
    exact (hT.isCompactlyUniversal fun i => hX i.1).isLocallyFinitelyPresentable
  · obtain ⟨T, hT, hTeq⟩ := hf j
    rw [show (Hom.functor f).obj x j =
      T.obj ((Pi.comap (fun i => X.cat i) Subtype.val).obj x) from Functor.congr_obj hTeq x]
    exact (hT.isCompactlyUniversal fun i => hX i.1).isFinitelyPresentable_obj _ fun i => hx i.1

/-- **Compactness is detected after a morphism with universal coordinates.** -/
theorem isCompact_of_comp (hf : IsUniversalHom f)
    (hX : ∀ i, IsLocallyFinitelyPresentable.{w} (X.cat i)) (g : Y ⟶ Z) {h : X ⟶ Z}
    (e : Hom.functor f ⋙ Hom.functor g ≅ Hom.functor h) (hh : Hom.IsCompact h) :
    Hom.IsCompact g := by
  classical
  intro y hy l
  choose T hT hTeq using hf
  have hcompact := fun j => (hT j).isCompactlyUniversal (fun i => hX i.1)
  have hfx : ∀ (x : X.total) (j : Fin Y.1),
      (Hom.functor f).obj x j = (T j).obj fun i => x i.1 :=
    fun x j => Functor.congr_obj (hTeq j) x
  obtain ⟨G, -, hG⟩ := exists_coord g rfl l
  have hgy : ∀ z : Y.total, (Hom.functor g).obj z l = G.obj fun j => z j.1 :=
    fun z => Functor.congr_obj hG z
  suffices key : ∀ (s : Finset (Fin Y.1)) (y : Y.total) (x : X.total),
      (∀ j, IsFinitelyPresentable.{w} (y j)) → (∀ i, IsFinitelyPresentable.{w} (x i)) →
        (∀ j, j ∉ s → y j = (Hom.functor f).obj x j) →
          IsFinitelyPresentable.{w} ((Hom.functor g).obj y l) by
    choose x₀ hx₀ using fun i : Fin X.1 =>
      have := hX i
      exists_isFinitelyPresentable (X.cat i)
    exact key Finset.univ y x₀ hy hx₀ fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y x hy hx hyx
    obtain rfl : y = (Hom.functor f).obj x := funext fun j => hyx j (Finset.notMem_empty j)
    exact (isCardinalPresentable _ Cardinal.aleph0.{w}).prop_of_iso
      (Pi.isoApp (e.app x) l).symm (hh x hx l)
  | @insert j₀ s hj₀ ih =>
    intro y x hy hx hyx
    by_cases hj : Hom.index g j₀ = some l
    · obtain ⟨h₁, h₂, h₃⟩ := Hom.additive_linear_preservesColimits_single_comp g hj y
      have hd := (hcompact j₀).detect
        (PrTensor.single y j₀ ⋙ Hom.functor g ⋙ Pi.eval (fun j => Z.cat j) l) ⟨h₁, h₂, h₃⟩
        fun z hz => ?_
      · have := hd (y j₀) (hy j₀)
        rwa [Functor.comp_obj, Functor.comp_obj, single_obj_apply_self] at this
      -- the tuple with one more coordinate in the image
      let x' : X.total := fun i =>
        if h' : Hom.index f i = some j₀ then z ⟨i, h'⟩ else x i
      have hx' : ∀ i, IsFinitelyPresentable.{w} (x' i) := fun i => by
        by_cases h' : Hom.index f i = some j₀
        · simp only [x', dif_pos h']
          exact hz _
        · simp only [x', dif_neg h']
          exact hx i
      refine ih ((PrTensor.single y j₀).obj ((T j₀).obj z)) x' (fun j => ?_) hx' fun j hjs => ?_
      · obtain rfl | hne := eq_or_ne j₀ j
        · rw [single_obj_self]
          exact (hcompact j₀).isFinitelyPresentable_obj z hz
        · rw [single_obj_of_ne _ hne]
          exact hy j
      · obtain rfl | hne := eq_or_ne j₀ j
        · rw [single_obj_self, hfx]
          refine congrArg (T j₀).obj (funext fun i => ?_)
          simp only [x', dif_pos i.2]
        · rw [single_obj_of_ne _ hne, hyx j (by simp [hjs, Ne.symm hne]), hfx, hfx]
          refine congrArg (T j).obj (funext fun i => ?_)
          have h' : ¬Hom.index f i.1 = some j₀ := fun h' =>
            hne (Option.some_injective _ (h'.symm.trans i.2))
          simp only [x', dif_neg h']
    · have hy' := ih ((PrTensor.single y j₀).obj ((Hom.functor f).obj x j₀)) x (fun j => ?_) hx
        fun j hjs => ?_
      · rw [hgy] at hy' ⊢
        have hne : ∀ j : {j : Fin Y.1 // Hom.index g j = some l}, j₀ ≠ j.1 :=
          fun j h' => hj ((congrArg (Hom.index g) h').trans j.2)
        have e : (fun j : {j : Fin Y.1 // Hom.index g j = some l} => y j.1) =
            fun j : {j : Fin Y.1 // Hom.index g j = some l} =>
              (PrTensor.single y j₀).obj ((Hom.functor f).obj x j₀) j.1 :=
          funext fun j => (single_obj_of_ne y (hne j) _).symm
        exact e ▸ hy'
      · obtain rfl | hne := eq_or_ne j₀ j
        · rw [single_obj_self, hfx]
          exact (hcompact j₀).isFinitelyPresentable_obj _ fun i => hx i.1
        · rw [single_obj_of_ne _ hne]
          exact hy j
      · obtain rfl | hne := eq_or_ne j₀ j
        · exact single_obj_self _ _ _
        · rw [single_obj_of_ne _ hne, hyx j (by simp [hjs, Ne.symm hne])]

end IsUniversalHom

end FactorizationHomology.Bridge
