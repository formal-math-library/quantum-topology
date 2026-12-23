/-
Finitely many simple objects reached from one object.
-/
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.AdjunctionAlgebra
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Multiplicity
import Canon.Lemmas.TensorCat.AlgebraRigidity

/-!
# Finiteness of the simple objects

Let the categories of 1-morphisms of a linear bicategory be finite semisimple over an
algebraically closed field and let every 1-morphism have a right adjoint. Up to equivalence only
finitely many simple objects receive a non-zero 1-morphism from a given object `a`
(`CategoryTheory.Bicategory.finite_equivalenceClasses_of_forall_exists_hom`).

Route: for a simple 1-morphism `l : a ⟶ b` into a simple object, with right adjoint `r`, the
counit splits, so `l ≫ r` is a separable algebra of `EndCat a` and `b` splits it. The hom spaces
of `l ≫ r` are bounded independently of `b`, so its underlying object has finitely many
possibilities, and each carries finitely many separable algebra structures. Two splittings of one
algebra are equivalent, because composing with the right adjoints identifies both categories of
1-morphisms out of `a` with the modules of the algebra, and composition with 1-morphisms is an
equivalence onto module functors for retracts of `a`.
-/

noncomputable section

universe w w' v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  (hB : ∀ a b : B, Linear.IsFiniteSemisimple k (a ⟶ b))
include hB

/-- Two objects that split one separable algebra through adjunctions with split counits are
equivalent. -/
theorem nonempty_equivalence_of_monadSplitting {a b b' : B} {R : Mon (EndCat a)}
    (hR : TensorCat.IsSeparableAlgebra R.X) {l : a ⟶ b} {r : b ⟶ a} {l' : a ⟶ b'} {r' : b' ⟶ a}
    (S : letI := monadOfAlgebra R; MonadSplitting R.X.hom l r)
    (S' : letI := monadOfAlgebra R; MonadSplitting R.X.hom l' r')
    {sec : 𝟙 b ⟶ r ≫ l} {sec' : 𝟙 b' ⟶ r' ≫ l'}
    (hsec : sec ≫ (@MonadSplitting.adj B _ a b R.X.hom (monadOfAlgebra R) l r S).counit = 𝟙 (𝟙 b))
    (hsec' : sec' ≫ (@MonadSplitting.adj B _ a b' R.X.hom (monadOfAlgebra R) l' r' S').counit =
      𝟙 (𝟙 b')) :
    Nonempty (Bicategory.Equivalence b b') := by
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have hi (c d : B) : IsIdempotentComplete (c ⟶ d) :=
    haveI := (hB c d).1
    inferInstance
  have hic (c : B) : IsIdempotentComplete (HomCat a c) := by
    have := (HomCat.isFiniteAbelian (hB a c)).toIsLocallyFinite
    have := HomCat.isSemisimple (hB a c)
    exact SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have := SplitAlgebra.homToMod_isEquivalence S sec hsec hR (hic b)
  have := SplitAlgebra.homToMod_isEquivalence S' sec' hsec' hR (hic b')
  have : (SplitAlgebra.homToMod S).Additive :=
    ⟨fun {g g' θ θ'} => Mod.hom_ext _ _ (LocallyLinear.add_whiskerRight k θ θ' r)⟩
  have : (SplitAlgebra.homToMod S).Linear k :=
    ⟨fun θ t => Mod.hom_ext _ _ (LocallyLinear.smul_whiskerRight t θ r)⟩
  have : (SplitAlgebra.homToMod S').Additive :=
    ⟨fun {g g' θ θ'} => Mod.hom_ext _ _ (LocallyLinear.add_whiskerRight k θ θ' r')⟩
  have : (SplitAlgebra.homToMod S').Linear k :=
    ⟨fun θ t => Mod.hom_ext _ _ (LocallyLinear.smul_whiskerRight t θ r')⟩
  let e₂ := (SplitAlgebra.homToMod S').asEquivalence
  let _ : e₂.functor.RightLinear (EndCat a) :=
    (inferInstance : (SplitAlgebra.homToMod S').RightLinear (EndCat a))
  let _ := TensorCat.inverseRightLinear (A := EndCat a) e₂
  have : e₂.functor.Additive := (inferInstance : (SplitAlgebra.homToMod S').Additive)
  have : e₂.functor.Linear k := (inferInstance : (SplitAlgebra.homToMod S').Linear k)
  have : e₂.inverse.Additive := inferInstance
  have : e₂.inverse.Linear k := inferInstance
  let e : HomCat a b ≌ HomCat a b' := (SplitAlgebra.homToMod S).asEquivalence.trans e₂.symm
  let _ : e.functor.RightLinear (EndCat a) :=
    (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).RightLinear (EndCat a))
  have : e.functor.Additive :=
    (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).Additive)
  have : e.functor.Linear k :=
    (inferInstance : (SplitAlgebra.homToMod S ⋙ e₂.inverse).Linear k)
  obtain ⟨E⟩ := SemisimpleModuleCat.nonempty_equivalence
    (N := homModule a b k (hB a b)) (M := homModule a b' k (hB a b')) e
  let F := homModulePseudofunctor k (hB a)
  have := fun c => homModulePseudofunctor_mapFunctor_isEquivalence k (hB a) sec _ hsec (hi b c)
  have := fun c => homModulePseudofunctor_mapFunctor_isEquivalence k (hB a) sec' _ hsec' (hi b' c)
  let f : b ⟶ b' := (F.mapFunctor b b').objPreimage E.hom
  let g : b' ⟶ b := (F.mapFunctor b' b).objPreimage E.inv
  let ef : F.map f ≅ E.hom := (F.mapFunctor b b').objObjPreimageIso E.hom
  let eg : F.map g ≅ E.inv := (F.mapFunctor b' b).objObjPreimageIso E.inv
  let u : 𝟙 b ≅ f ≫ g := (F.mapFunctor b b).preimageIso (F.mapId b ≪≫ E.unit ≪≫
    whiskerRightIso ef.symm E.inv ≪≫ whiskerLeftIso (F.map f) eg.symm ≪≫ (F.mapComp f g).symm)
  let v : g ≫ f ≅ 𝟙 b' := (F.mapFunctor b' b').preimageIso (F.mapComp g f ≪≫
    whiskerLeftIso (F.map g) ef ≪≫ whiskerRightIso eg E.hom ≪≫ E.counit ≪≫ (F.mapId b').symm)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u v⟩

variable [IsAlgClosed k]

/-- The algebra of a non-zero 1-morphism into a simple object, on one of finitely many underlying
objects. -/
theorem exists_monadSplitting_of_simple (hadj : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) (a : B) :
    ∃ (n : ℕ) (R : Fin n → Mon (EndCat a)), ∀ b : B, Simple (𝟙 b) →
      (∃ f : a ⟶ b, ¬ IsZero f) → ∃ (i : Fin n) (l : a ⟶ b) (r : b ⟶ a),
        letI := monadOfAlgebra (R i)
        TensorCat.IsSeparableAlgebra (R i).X ∧ ∃ (S : MonadSplitting (R i).X.hom l r)
          (sec : 𝟙 b ⟶ r ≫ l), sec ≫ S.adj.counit = 𝟙 (𝟙 b) := by
  classical
  have := (hB a a).1
  have := EndCat.monoidalPreadditive (a := a) k
  have := EndCat.monoidalLinear (a := a) k
  have : ∀ Y Z : EndCat a, Module.Finite k (Y ⟶ Z) := fun Y Z => (hB a a).2.1 Y.hom Z.hom
  obtain ⟨J, _, S, hS, hdec⟩ := (hB a a).exists_family
  choose D hD using fun j => exists_forall_finrank_comp_le a hB (S j)
  let I := Σ n : Fin (∑ j, D j + 1), Fin n → J
  let X : I → EndCat a := fun p => EndCat.of (⨁ fun i => S (p.2 i))
  choose n R hR using fun p => TensorCat.AlgebraRigidity.exists_finite_separable_algebras k (X p)
  let e := Fintype.equivFin (Σ p, Fin (n p))
  refine ⟨_, fun q => R (e.symm q).1 (e.symm q).2, fun b hb hf => ?_⟩
  obtain ⟨f, hf⟩ := hf
  have := (hB a b).1
  obtain ⟨m, A, c, hA, ⟨hc⟩, ⟨ec⟩⟩ := IsPresemisimple.isSemisimpleObject f
  obtain ⟨j₀⟩ : Nonempty (Fin m) := by
    by_contra hm
    rw [not_nonempty_iff] at hm
    refine hf (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) ec.symm)
    rw [← IsBilimit.total hc, Finset.univ_eq_empty, Finset.sum_empty]
  let l : a ⟶ b := A j₀
  have hl : Simple l := hA j₀
  obtain ⟨r, ⟨adj⟩⟩ := (hadj l).1
  have hε : adj.counit ≠ 0 := fun h0 => id_nonzero l <| by
    have hz : leftZigzag adj.unit adj.counit = 0 := by
      have h1 : l ◁ (0 : r ≫ l ⟶ 𝟙 b) = 0 := (whiskerLeftLinear k l _ _).map_zero
      simp [bicategoricalComp, h0, h1]
    rw [adj.left_triangle] at hz
    calc 𝟙 l = (λ_ l).inv ≫ ((λ_ l).hom ≫ (ρ_ l).inv) ≫ (ρ_ l).hom := by simp
      _ = 0 := by rw [hz, zero_comp, comp_zero]
  obtain ⟨sec, hsec⟩ : ∃ sec : 𝟙 b ⟶ r ≫ l, sec ≫ adj.counit = 𝟙 (𝟙 b) := by
    have := (hB b b).1
    obtain ⟨m', A', c', hA', ⟨hc'⟩, ⟨ec'⟩⟩ := IsPresemisimple.isSemisimpleObject (r ≫ l)
    obtain ⟨i, hi⟩ : ∃ i, c'.ι i ≫ ec'.hom ≫ adj.counit ≠ 0 := by
      by_contra! hall
      refine hε ?_
      rw [← cancel_epi ec'.hom, comp_zero, ← Category.id_comp (ec'.hom ≫ adj.counit),
        ← IsBilimit.total hc', Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hall, comp_zero]
    have := hA' i
    have := (hB b b).isIso_of_ne_zero hi
    exact ⟨inv (c'.ι i ≫ ec'.hom ≫ adj.counit) ≫ c'.ι i ≫ ec'.hom, by simp⟩
  have hX : ∀ j, Module.finrank k (S j ⟶ l ≫ r) ≤ D j := fun j => by
    refine le_trans ?_ (hD j b l hl)
    have := (hB a b).2.1 (S j ≫ l) l
    let φ : (S j ⟶ l ≫ r) →ₗ[k] (S j ≫ l ⟶ l) :=
      Linear.rightComp k (S j ≫ l) ((α_ l r l).hom ≫ l ◁ adj.counit ≫ (ρ_ l).hom) ∘ₗ
        whiskerRightLinear k (S j) (l ≫ r) l
    refine LinearMap.finrank_le_finrank_of_injective (f := φ) fun t t' h => ?_
    have key : ∀ s : S j ⟶ l ≫ r, s = (ρ_ (S j)).inv ≫ S j ◁ adj.unit ≫
        (α_ (S j) l r).inv ≫ φ s ▷ r := fun s => by
      symm
      calc _ = 𝟙 _ ⊗≫ (S j ◁ adj.unit ≫ s ▷ (l ≫ r)) ⊗≫ l ◁ (adj.counit ▷ r) ⊗≫ 𝟙 _ := by
            simp only [φ, LinearMap.coe_comp, Function.comp_apply, Linear.rightComp_apply,
              whiskerRightLinear, LinearMap.coe_mk, AddHom.coe_mk]
            bicategory
        _ = s ⊗≫ l ◁ rightZigzag (𝟙 _ ⊗≫ adj.unit) adj.counit ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; bicategory
        _ = _ := by
            rw [show (𝟙 (𝟙 a) ⊗≫ adj.unit) = adj.unit by bicategory, adj.right_triangle]
            bicategory
    rw [key t, key t', h]
  obtain ⟨m', idx, ⟨eX⟩⟩ := exists_iso_biproduct_le a hB S hS hdec D (l ≫ r) hX
  have hsep := isSeparableAlgebra_adjunctionAlgebra adj hsec
  obtain ⟨i, ⟨φ⟩⟩ := hR ⟨m', idx⟩ (adjunctionAlgebra adj) hsep ⟨EndCat.isoMk eX⟩
  refine ⟨e ⟨⟨m', idx⟩, i⟩, l, r, ?_⟩
  dsimp only
  suffices key : ∀ q, q = (⟨⟨m', idx⟩, i⟩ : Σ p, Fin (n p)) →
      letI := monadOfAlgebra (R q.1 q.2)
      TensorCat.IsSeparableAlgebra (R q.1 q.2).X ∧
        ∃ (S : MonadSplitting (R q.1 q.2).X.hom l r) (sec : 𝟙 b ⟶ r ≫ l),
          sec ≫ S.adj.counit = 𝟙 (𝟙 b) from key _ (Equiv.symm_apply_apply e _)
  rintro q rfl
  obtain ⟨T, hT⟩ := exists_monadSplitting_of_iso adj φ
  exact ⟨@TensorCat.FullCentre.isSeparableAlgebra_of_iso (EndCat a) _ _
    (adjunctionAlgebra adj).X _ (adjunctionAlgebra adj).mon (R _ _).mon
    ((Mon.forget (EndCat a)).mapIso φ) φ.hom.isMonHom_hom hsep, T, sec, by rw [hT]; exact hsec⟩

/-- **Finitely many simple objects.** If every simple object receives a non-zero 1-morphism from
`a`, there are finitely many simple objects up to equivalence. -/
theorem finite_equivalenceClasses_of_forall_exists_hom
    (hadj : ∀ {a b : B} (f : a ⟶ b), HasAdjoints f) (a : B)
    (ha : ∀ b : B, Simple (𝟙 b) → ∃ f : a ⟶ b, ¬ IsZero f) :
    Finite (Quot fun X Y : {X : B // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  classical
  obtain ⟨n, R, hR⟩ := exists_monadSplitting_of_simple hB hadj a
  choose i l r hsep S sec hsec using fun b : {X : B // Simple (𝟙 X)} => hR b.1 b.2 (ha b.1 b.2)
  refine Finite.of_surjective
    (fun q : Set.range i => Quot.mk _ (Set.rangeSplitting i q)) fun x => ?_
  induction x using Quot.ind with | mk b => ?_
  refine ⟨⟨i b, b, rfl⟩, Quot.sound ?_⟩
  have key : ∀ c, i c = i b → Nonempty (Bicategory.Equivalence c.1 b.1) := by
    intro c hc
    have hTc : ∀ (q : Fin n), i c = q →
        letI := monadOfAlgebra (R q)
        ∃ (l : a ⟶ c.1) (r : c.1 ⟶ a) (T : MonadSplitting (R q).X.hom l r)
          (s : 𝟙 c.1 ⟶ r ≫ l), s ≫ T.adj.counit = 𝟙 (𝟙 c.1) := by
      rintro q rfl
      exact ⟨l c, r c, S c, sec c, hsec c⟩
    obtain ⟨l', r', T, s, hs⟩ := hTc _ hc
    exact nonempty_equivalence_of_monadSplitting hB (hsep b) T (S b) hs (hsec b)
  exact key _ (Set.apply_rangeSplitting i _)

end CategoryTheory.Bicategory
