import Canon.Lemmas.ComplementaryLemmas.ModuleAction.Generators
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Pi.Monoidal

/-!
# Base change for families of objects

Let `M` be a monoidal category with colimits that the tensor product preserves. For a family of sets
`X(s)`, `s ∈ S`, the families of objects of `M` over `S` act on those over `Z = Σ s, X(s)` by
`(A · V)(s, x) = A(s) ⊗ V(s, x)`. For a map `f : S' → S` the families over `S' ×_S Z` are the base
change of those over `Z` along the restriction of families from `S` to `S'`.

## Main results

* `ComplementaryLemmas.ModuleAction.isLinear_restrictFam`: restriction of families is linear.
* `ComplementaryLemmas.ModuleAction.isBaseChange_restrictFam`: the base change.
* `ComplementaryLemmas.ModuleAction.isCocomplete_moduleCat`: modules over a ring satisfy the hypothesis.
-/

open CategoryTheory Limits MonoidalCategory

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction Functor.LaxMonoidal

/-- The category of modules over a commutative ring has colimits, and the tensor product preserves
them. -/
theorem isCocomplete_moduleCat.{u} (R : Type u) [CommRing R] :
    IsCocomplete (selfLeftAction (ModuleCat.{u} R)) where
  hasColimits := inferInstance
  preservesColimits_actionLeft A := inferInstanceAs (PreservesColimits (tensorLeft A))
  preservesColimits_actionRight A :=
    have : PreservesColimits (tensorLeft A) := inferInstance
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

variable (M : Type 1) [Category.{0} M]

/-- The restriction of families along a map. -/
abbrev restrictFam {Z Z' : Type} (g : Z' → Z) : (Z → M) ⥤ (Z' → M) :=
  Functor.pi' fun z => Pi.eval (fun _ => M) (g z)

section Colimits

/-- Families of objects of a category with colimits have colimits. -/
theorem hasColimits_pi [HasColimits M] (Z : Type) : HasColimits (Z → M) :=
  ⟨fun _ _ => ⟨fun F => pi.hasColimit_of_hasColimit_comp_eval (F := F)⟩⟩

/-- The value of a family at a point preserves colimits. -/
theorem preservesColimits_eval [HasColimits M] {Z : Type} (z : Z) :
    PreservesColimits (Pi.eval (fun _ : Z => M) z) :=
  ⟨⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (pi.coconeOfCoconeEvalIsColimit fun z => colimit.isColimit (F ⋙ Pi.eval _ z))
    ((colimit.isColimit (F ⋙ Pi.eval _ z)).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩⟩

variable {M} in
/-- A functor to families preserves colimits if its values at the points do. -/
theorem preservesColimits_of_eval {ℳ : Type 1} [Category.{0} ℳ] {Z : Type} (K : ℳ ⥤ (Z → M))
    (hK : ∀ z, PreservesColimits (K ⋙ Pi.eval _ z)) : PreservesColimits K :=
  ⟨⟨fun {F} => ⟨fun {c} hc => ⟨pi.coconeOfCoconeEvalIsColimit (F := F ⋙ K)
    (c := fun z => (K ⋙ Pi.eval _ z).mapCocone c) fun z =>
      isColimitOfPreserves (K ⋙ Pi.eval _ z) hc⟩⟩⟩⟩

/-- Restriction of families preserves colimits. -/
theorem preservesColimits_restrictFam [HasColimits M] {Z Z' : Type} (g : Z' → Z) :
    PreservesColimits (restrictFam M g) :=
  preservesColimits_of_eval _ fun z => preservesColimits_eval M (g z)

end Colimits

variable [MonoidalCategory M]

/-- The action `(A · V)(s, x) = A(s) ⊗ V(s, x)` of the families over `S` on those over
`Σ s, X(s)`. -/
abbrev famAct {S : Type} (X : S → Type) : MonoidalLeftAction (S → M) ((Σ s, X s) → M) :=
  actionOfMonoidalFunctorToEndofunctorMop (restrictFam M Sigma.fst ⋙
    curriedActionMop ((Σ s, X s) → M) ((Σ s, X s) → M))

variable {M}

/-- The families over `Σ s, X(s)` are a cocomplete module category. -/
theorem isCocomplete_famAct (hM : IsCocomplete (selfLeftAction M)) {S : Type} (X : S → Type) :
    IsCocomplete (famAct M X) where
  hasColimits := have := hM.hasColimits; hasColimits_pi M _
  preservesColimits_actionLeft A := preservesColimits_of_eval _ fun z => by
    have := hM.hasColimits
    have := preservesColimits_eval M z
    have := hM.preservesColimits_actionLeft (A z.1)
    exact inferInstanceAs (PreservesColimits (Pi.eval (fun _ => M) z ⋙ actionLeft M (A z.1)))
  preservesColimits_actionRight V := preservesColimits_of_eval _ fun z => by
    have := hM.hasColimits
    have := preservesColimits_eval M z.1
    have := hM.preservesColimits_actionRight (V z)
    exact inferInstanceAs (PreservesColimits
      (Pi.eval (fun _ => M) z.1 ⋙ actionRight (C := M) (V z)))

/-- The restriction along a map `Σ s', X'(s') → Σ s, X(s)` over `f : S' → S` is linear. -/
theorem isLinear_restrictFam [HasColimits M] {S S' : Type} {X : S → Type} {X' : S' → Type}
    (f : S' → S) (g : ∀ s, X' s → X (f s)) :
    IsLinear (restrictFam M f) (famAct M X) (famAct M X')
      (restrictFam M fun z => ⟨f z.1, g z.1 z.2⟩) (Iso.refl _) where
  preservesColimits := preservesColimits_restrictFam M _
  unit V := by
    ext z
    change 𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ 𝟙 _ ≫ (𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ (λ_ _).hom) =
      𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ (λ_ _).hom
    simp only [id_whiskerRight, Category.id_comp]
  assoc A B V := by
    ext z
    change 𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ 𝟙 _ ≫ (𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ (α_ _ _ _).hom) =
      (𝟙 _ ▷ V ⟨f z.1, g z.1 z.2⟩ ≫ (α_ _ _ _).hom) ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The restriction along a section of `Σ s, X(s) → S` is linear. -/
theorem isLinear_section [HasColimits M] {S : Type} {X : S → Type} (r : ∀ s, X s) :
    IsLinear (𝟭 (S → M)) (famAct M X) (selfLeftAction (S → M))
      (restrictFam M fun s => ⟨s, r s⟩) (Iso.refl _) where
  preservesColimits := preservesColimits_restrictFam M _
  unit V := by
    ext s
    change 𝟙 _ ▷ V ⟨s, r s⟩ ≫ 𝟙 _ ≫ (𝟙 _ ▷ V ⟨s, r s⟩ ≫ (λ_ _).hom) = (λ_ _).hom
    simp only [id_whiskerRight, Category.id_comp]
  assoc A B V := by
    ext s
    change 𝟙 _ ▷ V ⟨s, r s⟩ ≫ 𝟙 _ ≫ (𝟙 _ ▷ V ⟨s, r s⟩ ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

section Generators

variable [HasColimits M] (hM : IsCocomplete (selfLeftAction M)) {S : Type} {X : S → Type} {I : Type}
  (k : (Σ s, X s) → I) (r : I → ∀ s, X s) (hr : ∀ z, r (k z) z.1 = z.2)

/-- The family with the value `𝟙` at the `z` with `k(z) = i`, and an initial object elsewhere. -/
noncomputable def unitAt (i : I) : (Σ s, X s) → M :=
  fun z => ∐ fun _ : PLift (k z = i) => 𝟙_ M

/-- The isomorphism of `𝟙` with the value of `unitAt k i` at `z`, for `k(z) = i`. -/
noncomputable def toUnitAt {i : I} {z : Σ s, X s} (p : k z = i) : 𝟙_ M ⟶ unitAt k i z :=
  Sigma.ι (fun _ : PLift (k z = i) => 𝟙_ M) ⟨p⟩

/-- `A ⊗ unitAt k i z` is `A ⊗ 𝟙` where `k(z) = i`, and an initial object elsewhere. -/
noncomputable def isColimitUnitAt (A : M) (i : I) (z : Σ s, X s) :
    IsColimit (Cofan.mk (A ⊗ unitAt k i z) fun p : PLift (k z = i) => A ◁ toUnitAt k p.down) :=
  have := hM.preservesColimits_actionLeft A
  isColimitCofanMkObjOfIsColimit (actionLeft M A) _ _ (coproductIsCoproduct _)

variable {k} in
include hM in
/-- Maps out of `A ⊗ unitAt k i z` agree if they agree on `A ⊗ 𝟙` where `k(z) = i`. -/
theorem unitAt_hom_ext {A B : M} {i : I} {z : Σ s, X s} {f g : A ⊗ unitAt k i z ⟶ B}
    (h : ∀ p : k z = i, A ◁ toUnitAt k p ≫ f = A ◁ toUnitAt k p ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (isColimitUnitAt hM k A i z) _ _ fun p => h p.down

include hr in
/-- The section `rᵢ` goes through every `z` with `k(z) = i`. -/
theorem section_eq {i : I} {z : Σ s, X s} (p : k z = i) : (⟨z.1, r i z.1⟩ : Σ s, X s) = z := by
  subst p
  rw [hr]

/-- The map `V(s, rᵢ(s)) ⊗ unitAt k i z ⟶ V(z)`, for `z` over `s`. -/
noncomputable def unitAtInj (i : I) (V : (Σ s, X s) → M) (z : Σ s, X s) :
    V ⟨z.1, r i z.1⟩ ⊗ unitAt k i z ⟶ V z :=
  Cofan.IsColimit.desc (isColimitUnitAt hM k _ i z) fun p =>
    (ρ_ _).hom ≫ eqToHom (congrArg V (section_eq k r hr p.down))

/-- Where `k(z) = i` the map `unitAtInj` is the right unitor. -/
theorem toUnitAt_unitAtInj {i : I} (V : (Σ s, X s) → M) {z : Σ s, X s} (p : k z = i) :
    V ⟨z.1, r i z.1⟩ ◁ toUnitAt k p ≫ unitAtInj hM k r hr i V z =
      (ρ_ _).hom ≫ eqToHom (congrArg V (section_eq k r hr p)) :=
  Cofan.IsColimit.fac (isColimitUnitAt hM k _ i z) _ ⟨p⟩

/-- The map `unitAtInj` is natural in `V`. -/
theorem unitAtInj_naturality (i : I) {V V' : (Σ s, X s) → M} (f : ∀ z, V z ⟶ V' z) (z : Σ s, X s) :
    f ⟨z.1, r i z.1⟩ ▷ unitAt k i z ≫ unitAtInj hM k r hr i V' z =
      unitAtInj hM k r hr i V z ≫ f z := by
  refine unitAt_hom_ext hM fun p => ?_
  have h {y : Σ s, X s} (h : y = z) :
      f y ≫ eqToHom (congrArg V' h) = eqToHom (congrArg V h) ≫ f z := by
    subst h
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [whisker_exchange_assoc, toUnitAt_unitAtInj, reassoc_of% toUnitAt_unitAtInj,
    rightUnitor_naturality_assoc, h (section_eq k r hr p)]

/-- The map `unitAtInj` is linear in `V`. -/
theorem unitAtInj_linear (i : I) (A : S → M) (V : (Σ s, X s) → M) (z : Σ s, X s) :
    A z.1 ◁ unitAtInj hM k r hr i V z = (α_ (A z.1) (V ⟨z.1, r i z.1⟩) (unitAt k i z)).inv ≫
      unitAtInj hM k r hr i (fun z => A z.1 ⊗ V z) z := by
  rw [← cancel_epi (α_ (A z.1) (V ⟨z.1, r i z.1⟩) (unitAt k i z)).hom, Iso.hom_inv_id_assoc]
  refine unitAt_hom_ext hM fun p => ?_
  have h : (A z.1 ⊗ V ⟨z.1, r i z.1⟩) ◁ toUnitAt k p ≫
      unitAtInj hM k r hr i (fun z => A z.1 ⊗ V z) z = (ρ_ (A z.1 ⊗ V ⟨z.1, r i z.1⟩)).hom ≫
        eqToHom (congrArg (A z.1 ⊗ ·) (congrArg V (section_eq k r hr p))) :=
    toUnitAt_unitAtInj hM k r hr (fun z => A z.1 ⊗ V z) p
  rw [h, associator_naturality_right_assoc, ← whiskerLeft_comp, toUnitAt_unitAtInj,
    whiskerLeft_comp, whiskerLeft_eqToHom, rightUnitor_tensor_hom, Category.assoc]

/-- The families `unitAt k i` generate the families over `Σ s, X(s)`: the coefficient of `V` at `i`
is the restriction of `V` along the section `rᵢ`. -/
noncomputable def famGenerators : Generators (famAct M X) (unitAt (M := M) k) where
  coeff i := restrictFam M fun s => ⟨s, r i s⟩
  coeffLin i := Iso.refl _
  isLinear i := isLinear_section (r i)
  inj i V := unitAtInj hM k r hr i V
  inj_naturality i _ _ f := funext fun z => unitAtInj_naturality hM k r hr i f z
  inj_linear i A V := funext fun z => by
    change A z.1 ◁ unitAtInj hM k r hr i V z =
      ((α_ (A z.1) (V ⟨z.1, r i z.1⟩) (unitAt k i z)).inv ≫ 𝟙 _ ▷ _) ≫ 𝟙 _ ▷ _ ≫
        unitAtInj hM k r hr i (fun z => A z.1 ⊗ V z) z
    rw [id_whiskerRight, Category.comp_id, Category.id_comp, unitAtInj_linear]
  isColimit V := ⟨Cofan.IsColimit.mk _ (fun t z =>
    eqToHom (congrArg V (section_eq k r hr rfl).symm) ≫ (ρ_ (V ⟨z.1, r (k z) z.1⟩)).inv ≫
      V ⟨z.1, r (k z) z.1⟩ ◁ toUnitAt k rfl ≫ t.inj (k z) z) (fun t i => by
    ext z
    refine unitAt_hom_ext hM fun p => ?_
    subst p
    change V ⟨z.1, r (k z) z.1⟩ ◁ toUnitAt k rfl ≫ unitAtInj hM k r hr (k z) V z ≫ eqToHom _ ≫
      (ρ_ _).inv ≫ V ⟨z.1, r (k z) z.1⟩ ◁ toUnitAt k rfl ≫ t.inj (k z) z =
        V ⟨z.1, r (k z) z.1⟩ ◁ toUnitAt k rfl ≫ t.inj (k z) z
    rw [reassoc_of% toUnitAt_unitAtInj hM k r hr V rfl, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Iso.hom_inv_id_assoc]) (fun t m hm => by
    ext z
    have h : unitAtInj hM k r hr (k z) V z ≫ m z = t.inj (k z) z := congrFun (hm (k z)) z
    change m z = eqToHom _ ≫ (ρ_ _).inv ≫ V ⟨z.1, r (k z) z.1⟩ ◁ toUnitAt k rfl ≫ t.inj (k z) z
    rw [← h, reassoc_of% toUnitAt_unitAtInj hM k r hr V rfl, Iso.inv_hom_id_assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])⟩

include hM in
/-- The families over `S' ×_S Z` are the base change of those over `Z = Σ s, X(s)`, by restriction
along `S' ×_S Z → Z`. -/
theorem isBaseChange_restrictFam {S' : Type} (f : S' → S) [∀ s, Nonempty (X s)] :
    IsBaseChange (restrictFam M f) (famAct M X) (famAct M fun s => X (f s))
      (restrictFam M fun z => ⟨f z.1, z.2⟩) (Iso.refl _) := by
  classical
  let r (i : Σ s, X s) : ∀ s, X s := Function.update (fun s => Classical.arbitrary (X s)) i.1 i.2
  have hr (i : Σ s, X s) : r i i.1 = i.2 := Function.update_self _ _ _
  let F := restrictFam M fun z : Σ s, X (f s) => (⟨f z.1, z.2⟩ : Σ s, X s)
  let b : Generators (famAct M X) (unitAt (M := M) id) := famGenerators hM id r hr
  let b' : Generators (famAct M fun s => X (f s)) fun i => F.obj (unitAt id i) :=
    famGenerators (I := Σ s, X s) hM (fun z : Σ s, X (f s) => ⟨f z.1, z.2⟩) (fun i s => r i (f s))
      fun z => hr ⟨f z.1, z.2⟩
  have := hM.hasColimits
  refine isBaseChange_of_generators (G := restrictFam M f) (F := F) (Iso.refl _) b b'
    (fun i V => Iso.refl _) ?_ ?_ (isLinear_restrictFam f fun _ x => x)
    (isCocomplete_famAct hM fun s => X (f s)) ?_
  · intro i V V' g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro i A V
    ext s
    change A (f s) ◁ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp only [whiskerLeft_id, Category.id_comp]
  · intro i V
    ext z
    change b'.inj i (F.obj V) z = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ b.inj i V ⟨f z.1, z.2⟩
    rw [id_whiskerRight, Category.id_comp]
    exact (Category.id_comp _).symm

end Generators

end ComplementaryLemmas.ModuleAction
