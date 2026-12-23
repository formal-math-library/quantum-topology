import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.ClassifyingStack
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.Support
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.TrivialTorsors
import Canon.Lemmas.ClassicalLanglands.RelativeDimensionUnique
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Tests for algebraic stacks as categories fibred in groupoids

The stack of a scheme `U` over `B` is the category of schemes over `U`. The schemes supported at
the point `(2)` of `Spec ℤ` form a stack with representable diagonal that is not algebraic.

The trivial torsors under the additive group have the point as an atlas, the affine line as its
fibre and as the scheme of automorphisms, and dimension `-1`; those under a constant group have
neither a representable diagonal nor a representable point. The classifying stack of a smooth
affine group of dimension `r` is algebraic of dimension `-r`. Trivial torsors under the functions
to a fixed group form a stack on sets with automorphisms.
-/

noncomputable section

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace AlgebraicStackTest

section General

variable {C : Type w} [Category.{v} C] {U : C}

/-- The slice over `U` is fibred in groupoids. -/
instance forget_isFiberedInGroupoids : (Over.forget U).IsFiberedInGroupoids where
  exists_lift {a R} f := ⟨Over.mk (f ≫ a.hom), Over.homMk f rfl,
    IsHomLift.map (p := Over.forget U) (Over.homMk (U := Over.mk (f ≫ a.hom)) (V := a) f rfl)⟩
  isStronglyCartesian {a b} φ :=
    { universal_property' := fun {a'} g φ' h => by
        let g' : a'.left ⟶ a.left := g
        have e : φ'.left = g' ≫ φ.left := (@IsHomLift.eq_of_isHomLift _ _ _ _ (Over.forget U) _ _
          (g ≫ (Over.forget U).map φ) φ' h).symm
        let χ : a' ⟶ a :=
          Over.homMk g' (by rw [← Over.w φ, ← Category.assoc, ← e, Over.w φ'])
        refine ⟨χ, ⟨IsHomLift.map (p := Over.forget U) χ, Over.OverMorphism.ext e.symm⟩,
          fun χ' hχ => Over.OverMorphism.ext ?_⟩
        exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (Over.forget U) _ _ g χ' hχ.1).symm }

variable {𝒴 : BasedCategory.{v, max w v} C}
  (F G : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Over.forget U)))

/-- The value of a based functor into the slice, as an object over `U`. -/
abbrev objOver (a : 𝒴.obj) : Over U :=
  F.obj a

/-- The value of a based functor into the slice on a map. -/
abbrev mapOver {a b : 𝒴.obj} (g : a ⟶ b) : objOver F a ⟶ objOver F b :=
  F.map g

theorem left_eq (a : 𝒴.obj) : (objOver F a).left = 𝒴.p.obj a :=
  F.w_obj a

theorem mapOver_left {a b : 𝒴.obj} (g : a ⟶ b) :
    (mapOver F g).left = eqToHom (left_eq F a) ≫ 𝒴.p.map g ≫ eqToHom (left_eq F b).symm :=
  Functor.congr_hom F.w g

/-- The map to `U` given by a based functor into the slice over `U`. -/
def toU (a : 𝒴.obj) : 𝒴.p.obj a ⟶ U :=
  eqToHom (left_eq F a).symm ≫ (objOver F a).hom

theorem map_toU {a b : 𝒴.obj} (g : a ⟶ b) : 𝒴.p.map g ≫ toU F b = toU F a := by
  rw [toU, toU, ← Over.w (mapOver F g), mapOver_left]
  simp

/-- The components of the isomorphism of based functors with the same maps to `U`. -/
def objIso (h : ∀ a, toU F a = toU G a) (a : 𝒴.obj) : objOver F a ≅ objOver G a :=
  Over.isoMk (eqToIso ((left_eq F a).trans (left_eq G a).symm)) (by
    have e := h a
    simp only [toU, eqToHom_comp_iff] at e
    simp [e])

theorem objIso_hom_left (h : ∀ a, toU F a = toU G a) (a : 𝒴.obj) :
    (objIso F G h a).hom.left = eqToHom ((left_eq F a).trans (left_eq G a).symm) :=
  rfl

/-- Based functors into the slice over `U` with the same maps to `U` are isomorphic. -/
def isoOfToU (h : ∀ a, toU F a = toU G a) : F ≅ G :=
  BasedNatIso.mkNatIso
    (NatIso.ofComponents (fun a => objIso F G h a)
      (fun {a b} g => by
        show mapOver F g ≫ (objIso F G h b).hom = (objIso F G h a).hom ≫ mapOver G g
        apply Over.OverMorphism.ext
        simp [objIso_hom_left, mapOver_left]))
    (fun a => IsHomLift.of_fac _ _ _ (left_eq F a) (left_eq G a) (by
      show _ = eqToHom _ ≫ (objIso F G h a).hom.left ≫ eqToHom _
      simp [objIso_hom_left]
      exact ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm))

variable {F G}

theorem app_left (α : F ⟶ G) (a : 𝒴.obj) :
    (α.toNatTrans.app a : objOver F a ⟶ objOver G a).left =
      eqToHom (left_eq F a) ≫ eqToHom (left_eq G a).symm := by
  have := α.isHomLift (rfl : 𝒴.p.obj a = _)
  exact (IsHomLift.fac' (BasedCategory.ofFunctor (Over.forget U)).p (𝟙 (𝒴.p.obj a))
    (α.toNatTrans.app a)).trans (by simp; rfl)

theorem toU_eq_of_hom (α : F ⟶ G) (a : 𝒴.obj) : toU F a = toU G a := by
  rw [toU, toU, ← Over.w (α.toNatTrans.app a : objOver F a ⟶ objOver G a), app_left]
  simp

theorem subsingleton_hom (α β : F ⟶ G) : α = β :=
  BasedNatTrans.homCategory.ext _ _ (NatTrans.ext (funext fun a =>
    Over.OverMorphism.ext ((app_left α a).trans (app_left β a).symm)))

/-- The slice over `U` is a stack when the presheaf of maps to `U` is a sheaf. -/
theorem forget_isStackInGroupoids (J : GrothendieckTopology C)
    (h : Presieve.IsSheaf J (yoneda.obj U)) : (Over.forget U).IsStackInGroupoids J where
  isEquivalence_restriction {S} R hR :=
    { faithful := ⟨fun _ => subsingleton_hom _ _⟩
      full := ⟨fun {F G} α => by
        have hFG : toU F (Over.mk (𝟙 S)) = toU G (Over.mk (𝟙 S)) :=
          ((h R hR).isSeparatedFor).ext fun Y f hf => by
            have e := toU_eq_of_hom α ⟨Over.mk f, hf⟩
            have eF := map_toU F (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 S))
            have eG := map_toU G (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 S))
            exact eF.trans (e.trans eG.symm)
        refine ⟨(isoOfToU F G fun a => ?_).hom, subsingleton_hom _ _⟩
        rw [← map_toU F (Over.homMk a.hom : a ⟶ Over.mk (𝟙 S)),
          ← map_toU G (Over.homMk a.hom : a ⟶ Over.mk (𝟙 S))]
        exact congrArg (_ ≫ ·) hFG⟩
      essSurj := ⟨fun F => by
        let x : Presieve.FamilyOfElements (yoneda.obj U) R.arrows :=
          fun Y f hf => toU F ⟨Over.mk f, hf⟩
        have hx : x.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e =>
          (map_toU F (ObjectProperty.homMk (Over.homMk g₁ rfl :
              Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₁) :
            (⟨Over.mk (g₁ ≫ f₁), R.downward_closed h₁ g₁⟩ : R.arrows.category) ⟶
              ⟨Over.mk f₁, h₁⟩)).trans
          (map_toU F (ObjectProperty.homMk (Over.homMk g₂ e.symm :
              Over.mk (g₁ ≫ f₁) ⟶ Over.mk f₂) :
            (⟨Over.mk (g₁ ≫ f₁), R.downward_closed h₁ g₁⟩ : R.arrows.category) ⟶
              ⟨Over.mk f₂, h₂⟩)).symm
        obtain ⟨t, ht, -⟩ := h R hR x hx
        let K : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
            (BasedCategory.ofFunctor (Over.forget U)) :=
          { toFunctor := Over.map t, w := rfl }
        refine ⟨K, ⟨isoOfToU _ F fun a => ?_⟩⟩
        show eqToHom _ ≫ (a.obj.hom ≫ t) = toU F a
        exact (Category.id_comp _).trans (ht a.obj.hom a.property)⟩ }

end General

section Scheme

variable {B : Scheme.{u}} (U : Over B)

/-- The slice over a scheme is a stack for the étale topology. -/
theorem forget_isStack_etale :
    (Over.forget U).IsStackInGroupoids (Scheme.etaleTopology.over B) :=
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  forget_isStackInGroupoids _ (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

variable {U}

/-- A map to a scheme is representable with a property stable under base change exactly when it
has the property: the fibre product is the fibre product of schemes. -/
theorem isSchematicAt_iff (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (x : Over U) : (Over.forget U).IsSchematicAt P x ↔ P x.hom.left := by
  constructor
  · intro h
    obtain ⟨c, φ, ψ, ⟨hl⟩, hP⟩ := h (Over.mk (𝟙 U))
    obtain ⟨χ, hχ, hχ'⟩ := BinaryFan.IsLimit.lift' hl (𝟙 x) (Over.homMk x.hom : x ⟶ Over.mk (𝟙 U))
    change χ ≫ φ = 𝟙 x at hχ
    have hψ : ψ.left = c.hom := by simpa using Over.w ψ
    have : IsIso φ := ⟨χ, BinaryFan.IsLimit.hom_ext hl
      (by simp [hχ]) (Over.OverMorphism.ext (by simp [hψ, Over.w φ])), hχ⟩
    have h₁ : IsIso φ.left := inferInstanceAs (IsIso ((Over.forget U).map φ))
    have h₂ : IsIso φ.left.left := inferInstanceAs (IsIso ((Over.forget B).map φ.left))
    have : x.hom.left = inv φ.left.left ≫ ψ.left.left := by
      rw [IsIso.eq_inv_comp, ← Over.comp_left, Over.w φ, hψ]
    rw [this]
    exact (P.cancel_left_of_respectsIso _ _).2 hP
  · intro h t
    refine ⟨Over.mk (pullback.fst x.hom t.hom ≫ x.hom), Over.homMk (pullback.fst _ _) rfl,
      Over.homMk (pullback.snd _ _) pullback.condition.symm, ⟨BinaryFan.IsLimit.mk _
        (fun a b => Over.homMk (pullback.lift a.left b.left (by rw [Over.w a, Over.w b]))
          (show pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ x.hom = _ by
            rw [pullback.lift_fst_assoc]; exact Over.w a))
        (fun a b => Over.OverMorphism.ext (pullback.lift_fst _ _ _))
        (fun a b => Over.OverMorphism.ext (pullback.lift_snd _ _ _))
        (fun a b m ha hb => Over.OverMorphism.ext (pullback.hom_ext
          ((congrArg CommaMorphism.left ha).trans (pullback.lift_fst _ _ _).symm)
          ((congrArg CommaMorphism.left hb).trans (pullback.lift_snd _ _ _).symm)))⟩, ?_⟩
    exact MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback x.hom t.hom).map (Over.forget B)) h

/-- The diagonal of a scheme has a property exactly when all equalisers into it have it. -/
theorem hasSchematicDiagonal_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    (Over.forget U).HasSchematicDiagonal P ↔
      ∀ (T : Over B) (f g : T ⟶ U), P (equalizer.ι f g).left := by
  constructor
  · intro h T f g
    obtain ⟨c, φ, ψ, hφψ, hP, huniv⟩ := h (Over.mk f) (Over.mk g) rfl
    have e : φ.left = ψ.left := by simpa using hφψ
    have hφ : φ.left ≫ f = φ.left ≫ g :=
      (Over.w φ).trans ((Over.w ψ).symm.trans (congrArg (· ≫ g) e.symm))
    let E : Over U := Over.mk (equalizer.ι f g ≫ f)
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := huniv E (Over.homMk (equalizer.ι f g) rfl)
      (Over.homMk (equalizer.ι f g) (equalizer.condition f g).symm) (by simp)
    let k : c ⟶ E :=
      Over.homMk (equalizer.lift φ.left hφ) (by simp [E]; exact Over.w φ)
    have hkχ : k ≫ χ = 𝟙 c :=
      (huniv c φ ψ hφψ).unique
        ⟨Over.OverMorphism.ext (by simp [k, hχ]), Over.OverMorphism.ext (by
          have := congrArg CommaMorphism.left hχ
          simp only [Over.comp_left, Over.homMk_left] at this
          simp [k, ← e, this])⟩
        ⟨Category.id_comp _, Category.id_comp _⟩
    have hχk : χ ≫ k = 𝟙 E := Over.OverMorphism.ext (equalizer.hom_ext (by
      have := congrArg CommaMorphism.left hχ
      simp only [Over.comp_left, Over.homMk_left] at this
      simpa [k] using this))
    have hi : IsIso χ := ⟨k, hχk, hkχ⟩
    have : (equalizer.ι f g).left = χ.left.left ≫ φ.left.left :=
      (congrArg (fun m : E ⟶ Over.mk f => m.left.left) hχ).symm
    rw [this]
    have h₁ : IsIso χ.left := inferInstanceAs (IsIso ((Over.forget U).map χ))
    have h₂ : IsIso χ.left.left := inferInstanceAs (IsIso ((Over.forget B).map χ.left))
    exact (P.cancel_left_of_respectsIso _ _).2 hP
  · intro h a b hab
    have e : a.left = b.left := hab
    refine ⟨Over.mk (equalizer.ι a.hom (eqToHom e ≫ b.hom) ≫ a.hom), Over.homMk (equalizer.ι _ _)
      rfl, Over.homMk (equalizer.ι _ _ ≫ eqToHom e)
        (by simpa using (equalizer.condition a.hom (eqToHom e ≫ b.hom)).symm), rfl,
      h _ _ _, fun c φ ψ hc => ?_⟩
    have hc' : φ.left ≫ eqToHom e = ψ.left := hc
    refine ⟨Over.homMk (equalizer.lift φ.left (by
        rw [← Category.assoc, hc', Over.w φ, Over.w ψ])) (by simp),
      ⟨Over.OverMorphism.ext (equalizer.lift_ι _ _), Over.OverMorphism.ext (by simp [hc'])⟩,
      fun χ hχ => Over.OverMorphism.ext (equalizer.hom_ext (by
        simpa using congrArg CommaMorphism.left hχ.1))⟩

variable (U)

/-- The identity of a scheme is an atlas. -/
theorem isSchematicAt_smooth_surjective :
    (Over.forget U).IsSchematicAt (@Smooth ⊓ @Surjective) (Over.mk (𝟙 U)) :=
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
  (isSchematicAt_iff _ _).2
    ⟨inferInstanceAs (Smooth (𝟙 U.left)), inferInstanceAs (Surjective (𝟙 U.left))⟩

/-- A scheme is an algebraic stack. -/
theorem isAlgebraicStack_forget : (Over.forget U).IsAlgebraicStack :=
  { toIsStackInGroupoids := forget_isStack_etale U
    hasSchematicDiagonal := (hasSchematicDiagonal_iff ⊤).2 fun _ _ _ => trivial
    exists_atlas := ⟨_, isSchematicAt_smooth_surjective U⟩ }

/-- An algebraic stack has a smooth surjection from a scheme. -/
theorem exists_smooth_surjection {𝒳 : Type w} [Category.{v} 𝒳] (p : 𝒳 ⥤ Over B)
    [p.IsAlgebraicStack] : ∃ x : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x :=
  Functor.IsAlgebraicStack.exists_atlas

/-- A scheme locally of finite type is a stack locally of finite type. -/
theorem isLocallyOfFiniteType_forget [LocallyOfFiniteType U.hom] :
    (Over.forget U).IsLocallyOfFiniteType :=
  ⟨Over.mk (𝟙 U), isSchematicAt_smooth_surjective U, ‹_›⟩

/-- A scheme smooth of relative dimension `n` is a smooth stack of dimension `n`. -/
theorem isSmoothOfDimension_forget (n : ℕ) [SmoothOfRelativeDimension n U.hom] :
    (Over.forget U).IsSmoothOfDimension n := by
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 0) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 0
  refine ⟨Over.mk (𝟙 U), isSchematicAt_smooth_surjective U, fun u => ?_⟩
  refine ⟨Over.mk (𝟙 U), 𝟙 _, 0, n, inferInstanceAs (IsOpenImmersion (𝟙 U.left)), ⟨u, rfl⟩,
    (isSchematicAt_iff _ _).2 (inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 U.left))), ‹_›,
    by simp⟩

/-- The base itself is a smooth stack of dimension `0` and of no other dimension. -/
theorem isSmoothOfDimension_base_iff [Nonempty B] (d : ℤ) :
    (Over.forget (Over.mk (𝟙 B))).IsSmoothOfDimension d ↔ d = 0 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
    have := (isSchematicAt_iff (@Smooth ⊓ @Surjective) x).1 hx
    have : Surjective x.hom.left := this.2
    obtain ⟨u, -⟩ := x.hom.left.surjective (Classical.arbitrary B)
    obtain ⟨x', j, r, n, -, ⟨u', -⟩, hr, hn, hd⟩ := h u
    have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension r) :=
      smoothOfRelativeDimension_isStableUnderBaseChange r
    have hr' := (isSchematicAt_iff _ x').1 hr
    have : x'.hom.left = x'.left.hom := by simpa using Over.w x'.hom
    rw [this] at hr'
    have : Nonempty x'.left.left := ⟨u'⟩
    have : n = r := SmoothOfRelativeDimension.unique x'.left.hom hn hr'
    omega
  · rintro rfl
    have : SmoothOfRelativeDimension 0 (Over.mk (𝟙 B)).hom :=
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 B))
    exact_mod_cast isSmoothOfDimension_forget (Over.mk (𝟙 B)) 0

/-- The empty category is not a stack: the empty scheme is covered by the empty sieve. -/
theorem empty_not_isStack :
    ¬(Functor.empty.{0} (Over B)).IsStackInGroupoids (Scheme.etaleTopology.over B) := by
  intro h
  let S : Over B := Over.mk (Scheme.emptyTo B)
  have hS : (⊥ : Sieve S) ∈ Scheme.etaleTopology.over B S := by
    rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ bot_le
      (Scheme.zariskiTopology_le_etaleTopology _
        (Scheme.bot_mem_grothendieckTopology (∅ : Scheme.{u})))
  have := h.isEquivalence_restriction (⊥ : Sieve S) hS
  let F : BasedFunctor (Functor.sieveBasedCategory (⊥ : Sieve S))
      (BasedCategory.ofFunctor (Functor.empty.{0} (Over B))) :=
    { toFunctor :=
        { obj := fun a => (a.property : False).elim
          map := fun {a} _ => (a.property : False).elim
          map_id := fun a => (a.property : False).elim
          map_comp := fun {a} _ _ _ _ => (a.property : False).elim }
      w := CategoryTheory.Functor.ext (fun a => (a.property : False).elim)
        (fun a => (a.property : False).elim) }
  exact (((Functor.empty.{0} (Over B)).restrictionFunctor (⊥ : Sieve S)).objPreimage F).obj
    (Over.mk (𝟙 S)) |>.as.elim

/-- The spectrum of a field is a stack locally of finite type over a field only if the extension
is algebraic: a point of a source locally of finite type has a finite residue extension. -/
theorem isAlgebraic_of_isLocallyOfFiniteType (K L : Type u) [Field K] [Field L] [Algebra K L]
    (h : (Over.forget
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))).IsLocallyOfFiniteType) :
    Algebra.IsAlgebraic K L := by
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
  obtain ⟨x, hx, hft⟩ := h
  have : Surjective x.hom.left := ((isSchematicAt_iff (@Smooth ⊓ @Surjective) x).1 hx).2
  obtain ⟨u, -⟩ := x.hom.left.surjective (Classical.arbitrary (Spec (CommRingCat.of L)))
  obtain ⟨V, hV, hu, -⟩ := x.left.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ u) isOpen_univ
  obtain ⟨V, hVa, rfl⟩ : ∃ V' : x.left.left.Opens, IsAffineOpen V' ∧ (V' : Set _) = V :=
    ⟨hV.choose, hV.choose_spec.1, hV.choose_spec.2⟩
  have : Nonempty (Spec Γ(x.left.left, V)) :=
    ⟨hVa.isoSpec.hom ⟨u, hu⟩⟩
  let j : Spec Γ(x.left.left, V) ⟶ Spec (CommRingCat.of L) := hVa.fromSpec ≫ x.hom.left
  let i : CommRingCat.of L ⟶ Γ(x.left.left, V) := Spec.preimage j
  let A : CommRingCat.{u} := Γ(x.left.left, V)
  have hfin : ((CommRingCat.ofHom (algebraMap K L) ≫ i).hom).FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_comp,
      Spec.map_preimage]
    have e : j ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = hVa.fromSpec ≫ x.left.hom := by
      rw [Category.assoc]
      exact congrArg (hVa.fromSpec ≫ ·) (Over.w x.hom)
    rw [e]
    have : LocallyOfFiniteType x.left.hom := hft
    infer_instance
  let : Algebra L A := i.hom.toAlgebra
  let : Algebra K A := (CommRingCat.ofHom (algebraMap K L) ≫ i).hom.toAlgebra
  have : IsScalarTower K L A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType K A := hfin
  have : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.1 ‹_›
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom K L (A ⧸ m))
    (RingHom.injective _)

end Scheme

section Supported

variable {B : Scheme.{u}} (Z : Set B)

/-- The schemes supported in a subset form a category fibred in groupoids. -/
theorem supported_isFiberedInGroupoids :
    (Scheme.supportedIn Z).ι.IsFiberedInGroupoids where
  exists_lift {a R} f :=
    let b : (Scheme.supportedIn Z).FullSubcategory :=
      ⟨R, Scheme.range_subset_of_hom Z f a.property⟩
    let φ : b ⟶ a := ObjectProperty.homMk f
    ⟨b, φ, IsHomLift.map (p := (Scheme.supportedIn Z).ι) φ⟩
  isStronglyCartesian {a b} φ :=
    { universal_property' := fun {a'} g φ' h => by
        refine ⟨ObjectProperty.homMk g, ⟨IsHomLift.map (p := (Scheme.supportedIn Z).ι)
          (ObjectProperty.homMk g : a' ⟶ a), (Scheme.supportedIn Z).ι.map_injective
            (@IsHomLift.eq_of_isHomLift _ _ _ _ (Scheme.supportedIn Z).ι _ _
              (g ≫ (Scheme.supportedIn Z).ι.map φ) φ' h)⟩,
          fun χ hχ => (Scheme.supportedIn Z).ι.map_injective
            (@IsHomLift.eq_of_isHomLift _ _ _ _ (Scheme.supportedIn Z).ι _ _ g χ hχ.1).symm⟩ }

/-- Into a full subcategory of the base there is at most one map of based functors. -/
theorem subsingleton_hom_supported {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    {F G : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)}
    (α β : F ⟶ G) :
    α = β := by
  refine BasedNatTrans.homCategory.ext α β (NatTrans.ext (funext fun a =>
    (Scheme.supportedIn Z).ι.map_injective ?_))
  have := α.isHomLift (rfl : 𝒴.p.obj a = _)
  have := β.isHomLift (rfl : 𝒴.p.obj a = _)
  exact (IsHomLift.fac' (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι).p (𝟙 (𝒴.p.obj a))
    (α.toNatTrans.app a)).trans (IsHomLift.fac'
      (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι).p (𝟙 (𝒴.p.obj a))
      (β.toNatTrans.app a)).symm

/-- A based functor into the supported schemes, on objects. -/
abbrev objSupported {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) (a : 𝒴.obj) :
    (Scheme.supportedIn Z).FullSubcategory :=
  F.obj a

theorem objSupported_obj {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) (a : 𝒴.obj) :
    (objSupported Z F a).obj = 𝒴.p.obj a :=
  F.w_obj a

/-- A based functor into the supported schemes, on maps. -/
abbrev mapSupported {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) {a b : 𝒴.obj}
    (g : a ⟶ b) : objSupported Z F a ⟶ objSupported Z F b :=
  F.map g

theorem mapSupported_hom {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) {a b : 𝒴.obj}
    (g : a ⟶ b) :
    (mapSupported Z F g).hom =
      eqToHom (objSupported_obj Z F a) ≫ 𝒴.p.map g ≫ eqToHom (objSupported_obj Z F b).symm :=
  Functor.congr_hom F.w g

/-- The components of the isomorphism of two based functors into the supported schemes. -/
def objIsoSupported {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F G : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) (a : 𝒴.obj) :
    objSupported Z F a ≅ objSupported Z G a :=
  (Scheme.supportedIn Z).isoMk
    (eqToIso ((objSupported_obj Z F a).trans (objSupported_obj Z G a).symm))

theorem objIsoSupported_hom {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F G : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) (a : 𝒴.obj) :
    (objIsoSupported Z F G a).hom.hom =
      eqToHom ((objSupported_obj Z F a).trans (objSupported_obj Z G a).symm) :=
  rfl

/-- Any two based functors into the supported schemes are isomorphic. -/
def isoSupported {𝒴 : BasedCategory.{u, u + 1} (Over B)}
    (F G : BasedFunctor 𝒴 (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι)) : F ≅ G :=
  BasedNatIso.mkNatIso
    (NatIso.ofComponents (fun a => objIsoSupported Z F G a)
      (fun {a b} g => by
        show mapSupported Z F g ≫ (objIsoSupported Z F G b).hom =
          (objIsoSupported Z F G a).hom ≫ mapSupported Z G g
        apply ObjectProperty.hom_ext
        simp [objIsoSupported_hom, mapSupported_hom]))
    (fun a => IsHomLift.of_fac _ _ _ (F.w_obj a) (G.w_obj a) (by
      show _ = eqToHom _ ≫ (objIsoSupported Z F G a).hom.hom ≫ eqToHom _
      simp [objIsoSupported_hom]
      have e : ∀ {x y z : Over B} (h₁ : x = y) (h₂ : y = z) (h₃ : z = x),
          𝟙 x = eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ := by
        rintro x y z rfl rfl h₃
        simp
      exact e _ _ _))


/-- The schemes supported in a subset form a stack: the support is local. -/
theorem supported_isStackInGroupoids :
    (Scheme.supportedIn Z).ι.IsStackInGroupoids (Scheme.etaleTopology.over B) where
  toIsFiberedInGroupoids := supported_isFiberedInGroupoids Z
  isEquivalence_restriction {S} R hR :=
    { faithful := ⟨fun _ => subsingleton_hom_supported Z _ _⟩
      full := ⟨fun {F G} α => ⟨(isoSupported Z F G).hom, subsingleton_hom_supported Z _ _⟩⟩
      essSurj := ⟨fun F => by
        have hS : Scheme.supportedIn Z S := Scheme.range_subset_of_sieve Z R hR fun Y f hf => by
          have := (F.obj ⟨Over.mk f, hf⟩).property
          rwa [show (F.obj ⟨Over.mk f, hf⟩).obj = Y from F.w_obj _] at this
        let K : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
            (BasedCategory.ofFunctor (Scheme.supportedIn Z).ι) :=
          { toFunctor := (Scheme.supportedIn Z).lift (Over.forget S)
              fun a => Scheme.range_subset_of_hom Z a.hom hS
            w := rfl }
        exact ⟨K, ⟨isoSupported Z _ F⟩⟩⟩ }

/-- The diagonal of the stack of schemes supported in a subset is an isomorphism. -/
theorem supported_hasSchematicDiagonal : (Scheme.supportedIn Z).ι.HasSchematicDiagonal ⊤ :=
  fun a b h => ⟨a, 𝟙 a, ObjectProperty.homMk (eqToHom h), by simp, trivial,
    fun c φ ψ hc => ⟨φ, ⟨Category.comp_id φ, (Scheme.supportedIn Z).ι.map_injective
      (by simpa using hc)⟩, fun χ hχ => (Category.comp_id χ).symm.trans hχ.1⟩⟩

/-- The schemes supported at `(2)` do not form an algebraic stack: no scheme maps smoothly onto
all the thickenings of the point. -/
theorem supported_not_isAlgebraicStack :
    ¬(Scheme.supportedIn Scheme.twoPoint.{u}).ι.IsAlgebraicStack := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_atlas
  let t : ℕ → (Scheme.supportedIn Scheme.twoPoint.{u}).FullSubcategory := fun n =>
    ⟨Scheme.thickening n, Scheme.supportedIn_thickening n⟩
  obtain ⟨c₀, φ₀, ψ₀, ⟨-⟩, -, hψ₀⟩ := hx (t 1)
  have : Surjective ψ₀.hom.left := hψ₀
  have : Fact (1 < 2 ^ 1) := ⟨by norm_num⟩
  have : Nonempty (t 1).obj.left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} (ZMod (2 ^ 1)))))
  obtain ⟨w₀, -⟩ := ψ₀.hom.left.surjective (Classical.arbitrary (t 1).obj.left)
  obtain ⟨V, N, hV, hN⟩ :=
    Scheme.exists_pow_two_eq_zero x.obj.hom x.property (φ₀.hom.left w₀)
  obtain ⟨c, φ, ψ, ⟨hl⟩, hψ, -⟩ := hx (t (N + 1))
  have : Smooth ψ.hom.left := hψ
  have hflat : Flat ψ.hom.left := inferInstance
  obtain ⟨χ, hχ, -⟩ := BinaryFan.IsLimit.lift' hl φ₀
    (ψ₀ ≫ ObjectProperty.homMk (Scheme.pointToThickening N))
  exact @Scheme.not_flat_to_thickening _ _ V N hN φ.hom.left ψ.hom.left hflat (χ.hom.left w₀)
    ((congrArg (fun m => m.hom.left w₀ ∈ V) hχ).mpr hV)

end Supported

/-- A category fibred in groupoids has an object over the source of every map to the image of an
object. -/
theorem exists_over_source {𝒮 : Type w} [Category.{v} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳]
    (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] (a : 𝒳) {R : 𝒮} (f : R ⟶ p.obj a) :
    ∃ b : 𝒳, p.obj b = R := by
  obtain ⟨b, φ, hφ⟩ := Functor.IsFiberedInGroupoids.exists_lift (p := p) f
  exact ⟨b, IsHomLift.domain_eq p f φ⟩

section Point

/-- A map over an isomorphism in a category fibred in groupoids is an isomorphism: the fibres are
groupoids. -/
theorem isIso_of_isIso_map {C : Type w} [Category.{v} C] {𝒳 : Type*} [Category 𝒳] (p : 𝒳 ⥤ C)
    [p.IsFiberedInGroupoids] {a b : 𝒳} (φ : a ⟶ b) [IsIso (p.map φ)] : IsIso φ :=
  Functor.IsStronglyCartesian.isIso_of_base_isIso p (p.map φ) φ

/-- Over a point the categories fibred in groupoids are the groupoids. -/
theorem isFiberedInGroupoids_point_iff {𝒳 : Type w} [Category.{v} 𝒳]
    (p : 𝒳 ⥤ Discrete PUnit.{1}) :
    p.IsFiberedInGroupoids ↔ ∀ {a b : 𝒳} (φ : a ⟶ b), IsIso φ := by
  constructor
  · intro h a b φ
    exact isIso_of_isIso_map p φ
  · intro h
    exact
      { exists_lift := fun {a R} f =>
          ⟨a, 𝟙 a, IsHomLift.of_fac p f (𝟙 a) (Subsingleton.elim _ _) rfl (Subsingleton.elim _ _)⟩
        isStronglyCartesian := fun φ =>
          have := h φ
          Functor.IsStronglyCartesian.of_isIso p (p.map φ) φ }

/-- A monoid that is not a group is not fibred in groupoids over a point. -/
theorem nat_not_isFiberedInGroupoids :
    ¬((Functor.const (SingleObj (Multiplicative ℕ))).obj
      (Discrete.mk PUnit.unit : Discrete PUnit.{1})).IsFiberedInGroupoids := fun h => by
  have : IsIso (C := SingleObj (Multiplicative ℕ)) (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℕ)) := (isFiberedInGroupoids_point_iff _).1 h _
  obtain ⟨g, hg, -⟩ := this.out
  have hg' : Multiplicative.toAdd (show Multiplicative ℕ from g) + 1 = 0 :=
    congrArg Multiplicative.toAdd (show (show Multiplicative ℕ from g) * .ofAdd 1 = 1 from hg)
  omega

end Point

section TrivialTorsors

variable {C : Type w} [Category.{v} C] {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}}

/-- The trivial torsors under any presheaf of groups are fibred in groupoids. -/
instance trivialTorsor_isFiberedInGroupoids : (TrivialTorsor.proj F).IsFiberedInGroupoids where
  exists_lift {a R} f :=
    ⟨⟨R⟩, ⟨f, 0⟩, IsHomLift.map (p := TrivialTorsor.proj F) (⟨f, 0⟩ : (⟨R⟩ : TrivialTorsor F) ⟶ a)⟩
  isStronglyCartesian {a b} φ :=
    { universal_property' := fun {a'} g φ' h => by
        have e : φ'.base = g ≫ φ.base := (@IsHomLift.eq_of_isHomLift _ _ _ _ (TrivialTorsor.proj F)
          _ _ (g ≫ (TrivialTorsor.proj F).map φ) φ' h).symm
        let g' : a'.base ⟶ a.base := g
        refine ⟨⟨g', φ'.val - F.map g'.op φ.val⟩, ⟨IsHomLift.map (p := TrivialTorsor.proj F)
          (⟨g', φ'.val - F.map g'.op φ.val⟩ : a' ⟶ a),
          TrivialTorsor.hom_ext e.symm (sub_add_cancel φ'.val _)⟩, fun χ hχ => ?_⟩
        have hb : g = χ.base := @IsHomLift.eq_of_isHomLift _ _ _ _ (TrivialTorsor.proj F)
          _ _ g χ hχ.1
        subst hb
        refine TrivialTorsor.hom_ext rfl (eq_sub_of_add_eq ?_)
        rw [← hχ.2, TrivialTorsor.comp_val] }

/-- A universal element on a scheme over `T` gives the isomorphisms of two trivial torsors over
`T`. -/
theorem exists_universalPair {T W : C} (π : W ⟶ T) (u : F.obj (op W))
    (hu : ∀ {Z : C} (h : Z ⟶ T) (s : F.obj (op Z)),
      ∃! k : Z ⟶ W, k ≫ π = h ∧ F.map k.op u = s)
    (c' : TrivialTorsor F) (φ' ψ' : c' ⟶ (⟨T⟩ : TrivialTorsor F)) (e : φ'.base = ψ'.base) :
    ∃! χ : c' ⟶ (⟨W⟩ : TrivialTorsor F),
      χ ≫ (⟨π, 0⟩ : (⟨W⟩ : TrivialTorsor F) ⟶ ⟨T⟩) = φ' ∧ χ ≫ ⟨π, u⟩ = ψ' := by
  obtain ⟨k, ⟨hk, hs⟩, huniq⟩ := hu φ'.base (ψ'.val - φ'.val)
  refine ⟨⟨k, φ'.val⟩, ⟨TrivialTorsor.hom_ext hk (by simp), TrivialTorsor.hom_ext (hk.trans e)
    (by simp [hs])⟩, fun χ ⟨h₁, h₂⟩ => ?_⟩
  have v₁ := congrArg TrivialTorsor.Hom.val h₁
  have v₂ := congrArg TrivialTorsor.Hom.val h₂
  simp only [TrivialTorsor.comp_val, map_zero, add_zero] at v₁ v₂
  exact TrivialTorsor.hom_ext (huniq _ ⟨congrArg TrivialTorsor.Hom.base h₁, by
    rw [← v₂, ← v₁, add_sub_cancel_left]⟩) v₁

/-- The product of the point with the trivial torsor over `T` lies over the object with the
universal element. -/
def isLimitPointFan {X T W : C} (hX : IsTerminal X) (π : W ⟶ T) (u : F.obj (op W))
    (hu : ∀ {Z : C} (h : Z ⟶ T) (s : F.obj (op Z)),
      ∃! k : Z ⟶ W, k ≫ π = h ∧ F.map k.op u = s) :
    IsLimit (BinaryFan.mk (TrivialTorsor.homMk (a := ⟨W⟩) (b := ⟨X⟩) (hX.from W) u)
      (TrivialTorsor.homMk (a := ⟨W⟩) (b := ⟨T⟩) π 0)) :=
  BinaryFan.IsLimit.mk _ (fun f g => ⟨(hu g.base (f.val - g.val)).choose, g.val⟩)
    (fun f g => TrivialTorsor.hom_ext (hX.hom_ext _ _)
      (by
        change g.val + F.map (hu g.base (f.val - g.val)).choose.op u = f.val
        rw [(hu g.base (f.val - g.val)).choose_spec.1.2, add_sub_cancel]))
    (fun f g => TrivialTorsor.hom_ext (hu g.base (f.val - g.val)).choose_spec.1.1 (by simp))
    (fun f g m h₁ h₂ => by
      have v₁ : m.val + F.map m.base.op u = f.val := congrArg TrivialTorsor.Hom.val h₁
      have v₂ : m.val + F.map m.base.op 0 = g.val := congrArg TrivialTorsor.Hom.val h₂
      rw [map_zero, add_zero] at v₂
      refine TrivialTorsor.hom_ext ((hu g.base (f.val - g.val)).choose_spec.2 _
        ⟨congrArg TrivialTorsor.Hom.base h₂, ?_⟩) v₂
      rw [← v₁, ← v₂, add_sub_cancel_left])

end TrivialTorsors

section AdditiveGroup

open Scheme.additiveGroup

variable (B : Scheme.{u})

/-- The point of the trivial torsors under the additive group. -/
abbrev point : TrivialTorsor (Scheme.additiveGroup B) :=
  ⟨Over.mk (𝟙 B)⟩

/-- The point is representable: over `T` its fibre is the affine line. -/
theorem isSchematicAt_point (P : MorphismProperty Scheme.{u})
    (hP : ∀ T, P (lineProj (B := B) T).left) :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).IsSchematicAt P (point B) := fun t =>
  ⟨⟨line t.base⟩, ⟨Over.mkIdTerminal.from _, coordinate t.base⟩, ⟨lineProj t.base, 0⟩,
    ⟨isLimitPointFan Over.mkIdTerminal (lineProj t.base) (coordinate t.base)
      fun h s => existsUnique_lift h s⟩, hP t.base⟩

/-- The point is a smooth surjection onto the trivial torsors under the additive group. -/
theorem isSchematicAt_point_smooth_surjective :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).IsSchematicAt (@Smooth ⊓ @Surjective) (point B) :=
  isSchematicAt_point B _ fun T =>
    have := smoothOfRelativeDimension_lineProj T
    ⟨SmoothOfRelativeDimension.smooth (n := 1) _, surjective_lineProj T⟩

/-- The affine line of a non-empty scheme is non-empty. -/
theorem nonempty_line (T : Over B) [Nonempty T.left] : Nonempty (line T).left :=
  (surjective_lineProj T).surj.nonempty

/-- The point is smooth of relative dimension one, and of no other: it is no isomorphism. -/
theorem isSchematicAt_point_smoothOfRelativeDimension_iff [Nonempty B] (r : ℕ) :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).IsSchematicAt
      (@SmoothOfRelativeDimension r) (point B) ↔ r = 1 := by
  constructor
  · intro h
    obtain ⟨c, φ, ψ, ⟨hl⟩, hr⟩ := h (point B)
    let e := hl.conePointUniqueUpToIso (isLimitPointFan Over.mkIdTerminal (lineProj (point B).base)
      (coordinate (point B).base) fun h s => existsUnique_lift h s)
    have he : e.inv ≫ ψ = ⟨lineProj (point B).base, 0⟩ :=
      hl.conePointUniqueUpToIso_inv_comp _ ⟨WalkingPair.right⟩
    have : IsIso e.inv.base.left := inferInstanceAs
      (IsIso ((TrivialTorsor.proj _ ⋙ Over.forget B).map e.inv))
    have h₁ : SmoothOfRelativeDimension r (lineProj (point B).base).left := by
      have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{u} r
      have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ hs
      rw [show (lineProj (point B).base).left = e.inv.base.left ≫ ψ.base.left from
        (congrArg (fun m => m.base.left) he).symm]
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension.{u} r) e.inv.base.left ψ.base.left).2 hr
    have : Nonempty (point B).base.left := ‹Nonempty B›
    have := nonempty_line B (point B).base
    exact SmoothOfRelativeDimension.unique _ h₁ (smoothOfRelativeDimension_lineProj _)
  · rintro rfl
    exact isSchematicAt_point B _ smoothOfRelativeDimension_lineProj

/-- The diagonal of the trivial torsors under the additive group is the affine line: it is
affine. -/
theorem hasSchematicDiagonal_additiveGroup :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).HasSchematicDiagonal @IsAffineHom := by
  intro ⟨T⟩ ⟨T'⟩ h
  obtain rfl : T = T' := h
  refine ⟨⟨line T⟩, ⟨lineProj T, 0⟩, ⟨lineProj T, coordinate T⟩, Category.comp_id _,
    inferInstanceAs (IsAffineHom (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)), fun c' φ' ψ' hc => ?_⟩
  exact exists_universalPair (lineProj T) (coordinate T) (fun h s => existsUnique_lift h s)
    c' φ' ψ' ((Category.comp_id _).symm.trans hc)

/-- The diagonal of the trivial torsors under the additive group is smooth of relative dimension
one, and of no other: their objects have automorphisms. -/
theorem hasSchematicDiagonal_smoothOfRelativeDimension_iff [Nonempty B] (r : ℕ) :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).HasSchematicDiagonal
      (@SmoothOfRelativeDimension r) ↔ r = 1 := by
  constructor
  · intro hd
    let o : Over B := Over.mk (𝟙 B)
    obtain ⟨c, φ, ψ, hc, hr, hu⟩ := hd ⟨o⟩ ⟨o⟩ rfl
    have hu' (c' : TrivialTorsor (Scheme.additiveGroup B)) (φ' ψ' : c' ⟶ ⟨o⟩)
        (e : φ'.base = ψ'.base) := exists_universalPair (lineProj o) (coordinate o)
      (fun h s => existsUnique_lift h s) c' φ' ψ' e
    let L : TrivialTorsor (Scheme.additiveGroup B) := ⟨line o⟩
    let φ₀ : L ⟶ ⟨o⟩ := ⟨lineProj o, 0⟩
    let ψ₀ : L ⟶ ⟨o⟩ := ⟨lineProj o, coordinate o⟩
    obtain ⟨χ, hχ, -⟩ := hu L φ₀ ψ₀ (Category.comp_id _)
    have hc' : φ.base = ψ.base := (Category.comp_id _).symm.trans hc
    obtain ⟨ω, hω, -⟩ := hu' c φ ψ hc'
    have : IsIso χ := ⟨ω,
      (hu' L φ₀ ψ₀ rfl).unique
        ⟨(Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) hω.1).trans hχ.1),
          (Category.assoc _ _ _).trans ((congrArg (χ ≫ ·) hω.2).trans hχ.2)⟩
        ⟨Category.id_comp _, Category.id_comp _⟩,
      (hu c φ ψ hc).unique
        ⟨(Category.assoc _ _ _).trans ((congrArg (ω ≫ ·) hχ.1).trans hω.1),
          (Category.assoc _ _ _).trans ((congrArg (ω ≫ ·) hχ.2).trans hω.2)⟩
        ⟨Category.id_comp _, Category.id_comp _⟩⟩
    have : IsIso χ.base.left :=
      inferInstanceAs (IsIso ((TrivialTorsor.proj _ ⋙ Over.forget B).map χ))
    have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{u} r
    have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ hs
    have h₁ : SmoothOfRelativeDimension r (lineProj o).left := by
      rw [show (lineProj o).left = χ.base.left ≫ φ.base.left from
        (congrArg (fun m => m.base.left) hχ.1).symm]
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension.{u} r) χ.base.left φ.base.left).2 hr
    have : Nonempty o.left := ‹Nonempty B›
    have := nonempty_line B o
    exact SmoothOfRelativeDimension.unique _ h₁ (smoothOfRelativeDimension_lineProj _)
  · rintro rfl ⟨T⟩ ⟨T'⟩ h
    obtain rfl : T = T' := h
    exact ⟨⟨line T⟩, ⟨lineProj T, 0⟩, ⟨lineProj T, coordinate T⟩, Category.comp_id _,
      smoothOfRelativeDimension_lineProj T, fun c' φ' ψ' hc => exists_universalPair (lineProj T)
        (coordinate T) (fun h s => existsUnique_lift h s) c' φ' ψ'
        ((Category.comp_id _).symm.trans hc)⟩

/-- The trivial torsors under the additive group have dimension `-1` and no other. -/
theorem isSmoothOfDimension_additiveGroup_iff [Nonempty B] (d : ℤ) :
    (TrivialTorsor.proj (Scheme.additiveGroup B)).IsSmoothOfDimension d ↔ d = -1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨c₀, φ₀, ψ₀, -, -, hs⟩ := hx (point B)
    obtain ⟨w₀, -⟩ := hs.surj (Classical.arbitrary B)
    obtain ⟨x', j, r, n, -, ⟨u', -⟩, hr, hn, hd⟩ := h (φ₀.base.left w₀)
    obtain ⟨c, φ, ψ, ⟨hl⟩, hψ⟩ := hr (point B)
    let e := (BinaryFan.isLimitFlip hl).conePointUniqueUpToIso (isLimitPointFan Over.mkIdTerminal
      (lineProj x'.base) (coordinate x'.base) fun h s => existsUnique_lift h s)
    have : IsIso e.inv.base.left := inferInstanceAs
      (IsIso ((TrivialTorsor.proj _ ⋙ Over.forget B).map e.inv))
    have hs' := smoothOfRelativeDimension_isStableUnderBaseChange.{u} r
    have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ hs'
    have h₁ : SmoothOfRelativeDimension r (line x'.base).hom := by
      have hw : ψ.base.left = c.base.hom := by simpa using Over.w ψ.base
      rw [show (line x'.base).hom = e.inv.base.left ≫ c.base.hom from (Over.w e.inv.base).symm]
      refine (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension.{u} r) e.inv.base.left _).2 ?_
      exact hw ▸ hψ
    have h₂ : SmoothOfRelativeDimension (1 + n) (line x'.base).hom :=
      have := smoothOfRelativeDimension_lineProj x'.base
      have : SmoothOfRelativeDimension n x'.base.hom := hn
      inferInstanceAs (SmoothOfRelativeDimension (1 + n) ((lineProj x'.base).left ≫ x'.base.hom))
    have : Nonempty x'.base.left := ⟨u'⟩
    have := nonempty_line B x'.base
    have := SmoothOfRelativeDimension.unique _ h₁ h₂
    omega
  · rintro rfl
    refine ⟨point B, isSchematicAt_point_smooth_surjective B, fun u => ⟨point B, 𝟙 _, 1, 0,
      inferInstanceAs (IsOpenImmersion (𝟙 B)), ⟨u, rfl⟩,
      (isSchematicAt_point_smoothOfRelativeDimension_iff B 1).2 rfl,
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 B)), by norm_num⟩⟩

variable (G : Type u) [AddCommGroup G] [Nontrivial G]

/-- The constant presheaf of a group on schemes over `B`. -/
abbrev constantGroup : (Over B)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of G)

/-- The diagonal of the trivial torsors under a non-trivial constant presheaf of groups is not
representable. -/
theorem constantGroup_not_hasSchematicDiagonal :
    ¬(TrivialTorsor.proj (constantGroup B G)).HasSchematicDiagonal ⊤ := by
  intro h
  let o : TrivialTorsor (constantGroup B G) := ⟨Over.mk (𝟙 B)⟩
  obtain ⟨c, φ, ψ, -, -, hu⟩ := h o o rfl
  let α : G := φ.val
  let β : G := ψ.val
  have key (g : G) : g = β - α := by
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hu o (𝟙 o) ⟨𝟙 _, g⟩ (Category.comp_id _)
    let γ : G := χ.val
    have v₁ : γ + α = 0 := congrArg TrivialTorsor.Hom.val h₁
    have v₂ : γ + β = g := congrArg TrivialTorsor.Hom.val h₂
    rw [← v₂, eq_neg_of_add_eq_zero_left v₁]
    abel
  obtain ⟨g, hg⟩ := exists_ne (β - α)
  exact hg (key g)

/-- No object of the trivial torsors under a non-trivial constant presheaf of groups gives a
representable map. -/
theorem constantGroup_not_isSchematicAt (x : TrivialTorsor (constantGroup B G)) :
    ¬(TrivialTorsor.proj (constantGroup B G)).IsSchematicAt ⊤ x := by
  intro h
  obtain ⟨c, φ, ψ, ⟨hl⟩, -⟩ := h x
  let α : G := φ.val
  let β : G := ψ.val
  have key (g : G) : g = β - α := by
    obtain ⟨χ, h₁, h₂⟩ := BinaryFan.IsLimit.lift' hl (𝟙 x) (⟨𝟙 _, g⟩ : x ⟶ x)
    let γ : G := χ.val
    have v₁ : γ + α = 0 := congrArg TrivialTorsor.Hom.val h₁
    have v₂ : γ + β = g := congrArg TrivialTorsor.Hom.val h₂
    rw [← v₂, eq_neg_of_add_eq_zero_left v₁]
    abel
  obtain ⟨g, hg⟩ := exists_ne (β - α)
  exact hg (key g)

end AdditiveGroup

section Sets

variable (G : Type u) [AddCommGroup G]

/-- The functions to a group, as a presheaf of groups on sets. -/
def functionsTo : (Type u)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (T.unop → G)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun s t => s (f.unop t)) fun _ _ => rfl)

theorem eqToHom_apply_apply {X Y : Type u} (h : X = Y) (h' : Y = X) (t : X) :
    eqToHom h' (eqToHom h t) = t := by
  cases h
  rfl

variable {G} {𝒴 : BasedCategory.{u, u + 1} (Type u)}
  (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (TrivialTorsor.proj (functionsTo G))))

/-- The value of a based functor into the trivial torsors, on objects. -/
abbrev objT (a : 𝒴.obj) : TrivialTorsor (functionsTo G) :=
  F.obj a

theorem objT_base (a : 𝒴.obj) : (objT F a).base = 𝒴.p.obj a :=
  F.w_obj a

/-- The value of a based functor into the trivial torsors, on maps. -/
abbrev mapT {a b : 𝒴.obj} (k : a ⟶ b) : objT F a ⟶ objT F b :=
  F.map k

theorem mapT_base {a b : 𝒴.obj} (k : a ⟶ b) :
    (mapT F k).base = eqToHom (objT_base F a) ≫ 𝒴.p.map k ≫ eqToHom (objT_base F b).symm :=
  Functor.congr_hom F.w k

/-- The function to the group on the source of a map given by a based functor. -/
def transition {a b : 𝒴.obj} (k : a ⟶ b) (t : 𝒴.p.obj a) : G :=
  (show (objT F a).base → G from (mapT F k).val) (eqToHom (objT_base F a).symm t)

theorem transition_comp {a b c : 𝒴.obj} (k : a ⟶ b) (l : b ⟶ c) (t : 𝒴.p.obj a) :
    transition F (k ≫ l) t = transition F k t + transition F l (𝒴.p.map k t) := by
  have e : (mapT F k).base (eqToHom (objT_base F a).symm t) =
      eqToHom (objT_base F b).symm (𝒴.p.map k t) := by
    rw [mapT_base]
    simp [eqToHom_apply_apply]
  have h : mapT F (k ≫ l) = mapT F k ≫ mapT F l := F.map_comp k l
  unfold transition
  rw [h, ← e]
  rfl

/-- The based functor into the trivial torsors with zero transition functions. -/
def zeroTransition (𝒴 : BasedCategory.{u, u + 1} (Type u)) (G : Type u) [AddCommGroup G] :
    BasedFunctor 𝒴 (BasedCategory.ofFunctor (TrivialTorsor.proj (functionsTo G))) where
  toFunctor :=
    { obj a := (⟨𝒴.p.obj a⟩ : TrivialTorsor (functionsTo G))
      map k := TrivialTorsor.homMk (𝒴.p.map k) 0
      map_id a := TrivialTorsor.hom_ext (𝒴.p.map_id a) rfl
      map_comp k l := TrivialTorsor.hom_ext (𝒴.p.map_comp k l) (by
        show (0 : 𝒴.p.obj _ → G) = 0 + (functionsTo G).map (𝒴.p.map k).op 0
        rw [map_zero]; exact (add_zero _).symm) }
  w := rfl

/-- A splitting of the transition functions trivialises a based functor. -/
def isoZeroTransition (τ : ∀ a, 𝒴.p.obj a → G)
    (hτ : ∀ {a b : 𝒴.obj} (k : a ⟶ b) (t : 𝒴.p.obj a),
      transition F k t + τ b (𝒴.p.map k t) = τ a t) :
    F ≅ zeroTransition 𝒴 G :=
  BasedNatIso.mkNatIso
    (NatIso.ofComponents (fun a =>
      { hom := (TrivialTorsor.homMk (eqToHom (objT_base F a))
            (fun t => τ a (eqToHom (objT_base F a) t)) :
          objT F a ⟶ (⟨𝒴.p.obj a⟩ : TrivialTorsor (functionsTo G)))
        inv := (TrivialTorsor.homMk (eqToHom (objT_base F a).symm) (fun t => -τ a t) :
          (⟨𝒴.p.obj a⟩ : TrivialTorsor (functionsTo G)) ⟶ objT F a)
        hom_inv_id := TrivialTorsor.hom_ext
          ((eqToHom_trans (objT_base F a) (objT_base F a).symm).trans (eqToHom_refl _ rfl))
          (funext fun t => add_neg_cancel (τ a (eqToHom (objT_base F a) t)))
        inv_hom_id := TrivialTorsor.hom_ext
          ((eqToHom_trans (objT_base F a).symm (objT_base F a)).trans (eqToHom_refl _ rfl))
          (funext fun t => by
            show -τ a t + τ a (eqToHom (objT_base F a) (eqToHom (objT_base F a).symm t)) = 0
            exact (congrArg (fun x => -τ a t + τ a x) (eqToHom_apply_apply _ _ t)).trans
              (neg_add_cancel (τ a t))) })
      (fun {a b} k => by
        refine TrivialTorsor.hom_ext ?_ (funext fun t => ?_)
        · show (mapT F k).base ≫ eqToHom (objT_base F b) = eqToHom (objT_base F a) ≫ 𝒴.p.map k
          simp [mapT_base]
        · show (show (objT F a).base → G from (mapT F k).val) t +
              τ b (eqToHom (objT_base F b) ((mapT F k).base t)) =
            τ a (eqToHom (objT_base F a) t) + 0
          rw [add_zero, ← hτ k]
          unfold transition
          simp [mapT_base, eqToHom_apply_apply]))
    (fun a => IsHomLift.of_fac _ _ _ (F.w_obj a) rfl (by
      show _ = eqToHom _ ≫ eqToHom (objT_base F a) ≫ eqToHom _
      exact ((congrArg _ (eqToHom_trans _ _)).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).symm))

/-- If every element of every object is reached from a chosen one-point object, the based functor
is trivial. -/
theorem nonempty_iso_zeroTransition [𝒴.p.Faithful] {S : Type u} (hom : ∀ a, 𝒴.p.obj a → S)
    (hhom : ∀ {a b : 𝒴.obj} (k : a ⟶ b) (t : 𝒴.p.obj a), hom b (𝒴.p.map k t) = hom a t)
    (pt : S → 𝒴.obj) (star : ∀ s, 𝒴.p.obj (pt s))
    (hpt : ∀ s (x : 𝒴.p.obj (pt s)), x = star s)
    (hlift : ∀ a (t : 𝒴.p.obj a) s, hom a t = s →
      ∃ k : pt s ⟶ a, 𝒴.p.map k (star s) = t) :
    Nonempty (F ≅ zeroTransition 𝒴 G) := by
  have huniq {a : 𝒴.obj} {s : S} (k l : pt s ⟶ a)
      (h : 𝒴.p.map k (star s) = 𝒴.p.map l (star s)) : k = l :=
    𝒴.p.map_injective (ConcreteCategory.hom_ext _ _ fun x => by rw [hpt s x]; exact h)
  let τ (a : 𝒴.obj) (t : 𝒴.p.obj a) : G :=
    -transition F (hlift a t _ rfl).choose (star _)
  refine ⟨isoZeroTransition F τ fun {a b} k t => ?_⟩
  have key : ∀ s (hs : hom b (𝒴.p.map k t) = s) (k' : pt s ⟶ b),
      𝒴.p.map k' (star s) = 𝒴.p.map k t → τ b (𝒴.p.map k t) = -transition F k' (star s) := by
    rintro s rfl k' hk'
    show -transition F _ (star _) = _
    rw [huniq (hlift b (𝒴.p.map k t) _ rfl).choose k'
      ((hlift b (𝒴.p.map k t) _ rfl).choose_spec.trans hk'.symm)]
  have hk := (hlift a t _ rfl).choose_spec
  rw [key _ (hhom k t) ((hlift a t _ rfl).choose ≫ k) (by
    rw [Functor.map_comp]
    exact congrArg (𝒴.p.map k) hk), transition_comp, hk]
  show _ + _ = -transition F (hlift a t _ rfl).choose (star _)
  abel

variable (G) in
/-- The trivial torsors under functions to a group form a stack on sets for the covers by jointly
surjective families: transition functions split and isomorphisms are determined at the points. -/
theorem functionsTo_isStackInGroupoids :
    (TrivialTorsor.proj (functionsTo G)).IsStackInGroupoids typesGrothendieckTopology := by
  refine { isEquivalence_restriction := fun {S} R hR => ?_ }
  let 𝒴 := BasedCategory.ofFunctor (Over.forget S)
  let 𝒵 := Functor.sieveBasedCategory R
  let pR (s : S) : 𝒵.obj := ⟨Over.mk (↾fun _ : PUnit.{u + 1} => s), hR s⟩
  have : 𝒵.p.Faithful := ⟨fun h => ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)⟩
  have : 𝒴.p.Faithful := ⟨fun h => Over.OverMorphism.ext h⟩
  have hY (F : BasedFunctor 𝒴 (BasedCategory.ofFunctor (TrivialTorsor.proj (functionsTo G)))) :
      Nonempty (F ≅ zeroTransition 𝒴 G) :=
    nonempty_iso_zeroTransition F (fun (a : Over S) t => a.hom t)
      (fun {a b : Over S} k t => ConcreteCategory.congr_hom (Over.w k) t)
      (fun s => Over.mk (↾fun _ : PUnit.{u + 1} => s)) (fun _ => PUnit.unit) (fun _ _ => rfl)
      (fun (a : Over S) t s hs => ⟨Over.homMk (↾fun _ => t)
        (ConcreteCategory.hom_ext _ _ fun _ => hs), rfl⟩)
  have hZ (F : BasedFunctor 𝒵 (BasedCategory.ofFunctor (TrivialTorsor.proj (functionsTo G)))) :
      Nonempty (F ≅ zeroTransition 𝒵 G) :=
    nonempty_iso_zeroTransition F (fun (a : R.arrows.category) t => a.obj.hom t)
      (fun {a b : R.arrows.category} k t => ConcreteCategory.congr_hom (Over.w k.hom) t)
      pR (fun _ => PUnit.unit) (fun _ _ => rfl)
      (fun (a : R.arrows.category) t s hs => ⟨ObjectProperty.homMk (Over.homMk (↾fun _ => t)
        (ConcreteCategory.hom_ext _ _ fun _ => hs)), rfl⟩)
  -- the automorphisms of the trivial functor
  let val {𝒲 : BasedCategory.{u, u + 1} (Type u)}
      (α : zeroTransition 𝒲 G ⟶ zeroTransition 𝒲 G) (a : 𝒲.obj) : 𝒲.p.obj a → G :=
    (α.toNatTrans.app a : (⟨𝒲.p.obj a⟩ : TrivialTorsor (functionsTo G)) ⟶ ⟨𝒲.p.obj a⟩).val
  have hval {𝒲 : BasedCategory.{u, u + 1} (Type u)}
      (α : zeroTransition 𝒲 G ⟶ zeroTransition 𝒲 G) {a b : 𝒲.obj} (k : a ⟶ b)
      (t : 𝒲.p.obj a) : val α b (𝒲.p.map k t) = val α a t := by
    have h := congrFun (congrArg TrivialTorsor.Hom.val (α.toNatTrans.naturality k)) t
    change 0 + val α b (𝒲.p.map k t) = val α a t + 0 at h
    simpa using h
  have hbase {𝒲 : BasedCategory.{u, u + 1} (Type u)}
      (α : zeroTransition 𝒲 G ⟶ zeroTransition 𝒲 G) (a : 𝒲.obj) :
      (α.toNatTrans.app a : (⟨𝒲.p.obj a⟩ : TrivialTorsor (functionsTo G)) ⟶ ⟨𝒲.p.obj a⟩).base =
        𝟙 _ := by
    have := α.isHomLift (rfl : 𝒲.p.obj a = _)
    exact (IsHomLift.fac' (BasedCategory.ofFunctor (TrivialTorsor.proj (functionsTo G))).p
      (𝟙 (𝒲.p.obj a)) (α.toNatTrans.app a)).trans (by simp; rfl)
  have hext {𝒲 : BasedCategory.{u, u + 1} (Type u)}
      (α β : zeroTransition 𝒲 G ⟶ zeroTransition 𝒲 G) (h : ∀ a t, val α a t = val β a t) :
      α = β :=
    BasedNatTrans.homCategory.ext _ _ (NatTrans.ext (funext fun a =>
      TrivialTorsor.hom_ext ((hbase α a).trans (hbase β a).symm) (funext (h a))))
  let r := (TrivialTorsor.proj (functionsTo G)).restrictionFunctor R
  have hr : r.obj (zeroTransition 𝒴 G) = zeroTransition 𝒵 G := rfl
  refine { faithful := ⟨fun {F F'} α β h => ?_⟩, full := ⟨fun {F F'} α => ?_⟩,
           essSurj := ⟨fun F => ?_⟩ }
  · obtain ⟨e⟩ := hY F
    obtain ⟨e'⟩ := hY F'
    have h' : r.map (e.inv ≫ α ≫ e'.hom) = r.map (e.inv ≫ β ≫ e'.hom) := by
      simp only [Functor.map_comp]
      exact congrArg (fun γ => r.map e.inv ≫ γ ≫ r.map e'.hom) h
    suffices e.inv ≫ α ≫ e'.hom = e.inv ≫ β ≫ e'.hom from
      (cancel_mono e'.hom).1 ((cancel_epi e.inv).1 this)
    refine hext _ _ fun (a : Over S) t => ?_
    let k : (Over.mk (↾fun _ : PUnit.{u + 1} => a.hom t) : Over S) ⟶ a := Over.homMk (↾fun _ => t)
    have hα := hval (e.inv ≫ α ≫ e'.hom) k PUnit.unit
    have hβ := hval (e.inv ≫ β ≫ e'.hom) k PUnit.unit
    exact hα.trans ((congrArg (fun γ => val (𝒲 := 𝒵) γ (pR (a.hom t)) PUnit.unit) h').trans
      hβ.symm)
  · obtain ⟨e⟩ := hY F
    obtain ⟨e'⟩ := hY F'
    let β : zeroTransition 𝒵 G ⟶ zeroTransition 𝒵 G := r.map e.inv ≫ α ≫ r.map e'.hom
    let γ : zeroTransition 𝒴 G ⟶ zeroTransition 𝒴 G :=
      { app := fun a : Over S => (TrivialTorsor.homMk (𝟙 _)
          (fun t => val β (pR (a.hom t)) PUnit.unit) :
            (⟨a.left⟩ : TrivialTorsor (functionsTo G)) ⟶ ⟨a.left⟩)
        naturality := fun (a b : Over S) k => TrivialTorsor.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm) (funext fun t => by
            show 0 + val β (pR (b.hom (k.left t))) PUnit.unit =
              val β (pR (a.hom t)) PUnit.unit + 0
            rw [zero_add, add_zero, ← ConcreteCategory.congr_hom (Over.w k) t]
            rfl)
        isHomLift' := fun a => IsHomLift.of_fac _ _ _ rfl rfl (by simp; rfl) }
    have hγ : r.map γ = β := hext _ _ fun (a : R.arrows.category) t =>
      hval β (ObjectProperty.homMk (Over.homMk (↾fun _ => t)) : pR (a.obj.hom t) ⟶ a) PUnit.unit
        |>.symm
    refine ⟨e.hom ≫ γ ≫ e'.inv, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, hγ]
    exact (show r.map e.hom ≫ (r.map e.inv ≫ α ≫ r.map e'.hom) ≫ r.map e'.inv = α from
      (Iso.hom_inv_id_assoc (r.mapIso e) _ ▸
        congrArg (r.map e.hom ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).trans ((congrArg (α ≫ ·) (r.mapIso e').hom_inv_id).trans
          (Category.comp_id α))))
  · obtain ⟨e⟩ := hZ F
    exact ⟨zeroTransition 𝒴 G, ⟨e.symm⟩⟩

variable (G)

/-- A trivial torsor under functions to a non-trivial group has a non-trivial automorphism over
the identity, so the stack is not that of a set. -/
theorem exists_automorphism_ne_id [Nontrivial G] :
    ∃ (a : TrivialTorsor (functionsTo G)) (φ : a ⟶ a), φ.base = 𝟙 _ ∧ φ ≠ 𝟙 a := by
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact ⟨⟨PUnit⟩, ⟨𝟙 _, fun _ => g⟩, rfl, fun h =>
    hg (congrFun (congrArg TrivialTorsor.Hom.val h) PUnit.unit)⟩

end Sets


section ClassifyingStack

open MonoidalCategory
open scoped MonObj

variable {B : Scheme.{u}} (G : Over B) [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] (r : ℕ) [SmoothOfRelativeDimension r G.hom]

/-- The classifying stack of a smooth affine group is an algebraic stack with affine diagonal,
smooth of dimension minus that of the group. -/
theorem classifyingStack_isAlgebraicStack [IsAffineHom G.hom] :
    (ClassicalLanglands.ClassifyingStack.toBase G).IsAlgebraicStack ∧
      (ClassicalLanglands.ClassifyingStack.toBase G).HasSchematicDiagonal @IsAffineHom ∧
        (ClassicalLanglands.ClassifyingStack.toBase G).IsSmoothOfDimension (-(r : ℤ)) :=
  ⟨ClassicalLanglands.ClassifyingStack.isAlgebraicStack (r := r),
    ClassicalLanglands.ClassifyingStack.hasSchematicDiagonal_isAffineHom,
    ClassicalLanglands.ClassifyingStack.isSmoothOfDimension⟩

/-- A section of the group other than the unit is an automorphism of the point of its classifying
stack over the identity other than the identity. -/
theorem classifyingStack_automorphism_ne_id (g : 𝟙_ (Over B) ⟶ G) (hg : g ≠ 1) :
    ∃ φ : ClassicalLanglands.ClassifyingStack.point G ⟶
        ClassicalLanglands.ClassifyingStack.point G,
      (ClassicalLanglands.ClassifyingStack.toBase G).map φ = 𝟙 _ ∧ φ ≠ 𝟙 _ :=
  ⟨ClassicalLanglands.ClassifyingStack.translate g, rfl, fun h =>
    hg ((ClassicalLanglands.ClassifyingStack.translate_eq_id_iff g).1 h)⟩

end ClassifyingStack

end AlgebraicStackTest


end
