import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.CentreInduced
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# The centraliser of one side of an invertibly centred algebra

Let `A` and `B` map to the centre of a tensor category `C` with images centralising each other,
and let `C` have an invertible bimodule to `D`, centred along a central functor of `B` onto `D`.
If `A` maps fully faithfully and has at least as many simple objects as `D`, then every compact
object of the centre that centralises `B` is a retract of an image of `A`.

* `BraidedDualizability.Objects.exists_retract_of_centraliser`: the statement.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.Objects

open Canon

universe w

section

variable (k : Type w) [Field k] {E : Type (w + 1)} [Category.{w} E] [Abelian E] [Linear k E]
  [IsIndFiniteSemisimple k E]

include k in
/-- A nonzero object whose only idempotents are zero and the identity is simple. -/
theorem simple_of_forall_idempotent {X : E} (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Simple X := by
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact absurd (by rw [← cancel_epi a.hom]; exact Cofan.IsColimit.hom_ext hc _ _ isEmptyElim) h0
  · have := hf i
    rcases h (a.inv ≫ cofanProj hc i ≫ c.inj i ≫ a.hom) (by simp) with he | he
    · exact absurd (by simpa using (c.inj i ≫ a.hom) ≫= he =≫ (a.inv ≫ cofanProj hc i))
        (id_nonzero (f i))
    · exact Simple.of_iso
        { hom := a.inv ≫ cofanProj hc i
          inv := c.inj i ≫ a.hom
          hom_inv_id := by simpa using he
          inv_hom_id := by simp }

include k in
/-- An object with finite-dimensional spaces of morphisms from each of finitely many simple
objects representing all classes is a finite sum of composites through them. -/
theorem exists_decomposition_of_finite_hom {J : Type*} [Finite J] (d : J → E)
    [∀ j, Simple (d j)] (hall : ∀ S : E, Simple S → ∃ j, Nonempty (d j ≅ S)) (X : E)
    (hfin : ∀ j, Module.Finite k (d j ⟶ X)) :
    ∃ (ι : Type w) (_ : Fintype ι) (s : ι → J) (p : ∀ i, X ⟶ d (s i)) (q : ∀ i, d (s i) ⟶ X),
      ∑ i, p i ≫ q i = 𝟙 X := by
  classical
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  choose s hs using fun i => hall (f i) (hf i)
  let e : ∀ i, d (s i) ≅ f i := fun i => (hs i).some
  have hfib : ∀ j, Finite {i // s i = j} := fun j => by
    let v : {i // s i = j} → (d j ⟶ X) := fun i =>
      eqToHom (congrArg d i.2.symm) ≫ (e i.1).hom ≫ c.inj i.1 ≫ a.hom
    have hv : LinearIndependent k v := by
      rw [linearIndependent_iff']
      intro S g hg i hi
      have h := hg =≫ (a.inv ≫ cofanProj hc i.1)
      rw [Preadditive.sum_comp, zero_comp, Finset.sum_eq_single i] at h
      · by_contra hne
        have h' : eqToHom (congrArg d i.2.symm) ≫ (e i.1).hom = 0 := by
          simpa [v, inv_smul_smul₀ hne] using congrArg (fun t => (g i)⁻¹ • t) h
        exact id_nonzero (d j) (by
          simpa using h' =≫ ((e i.1).inv ≫ eqToHom (congrArg d i.2)))
      · intro l _ hl
        simp [v, inj_cofanProj_ne hc (fun h' : l.1 = i.1 => hl (Subtype.ext h'))]
      · exact fun h' => absurd hi h'
    have := hfin j
    exact hv.finite
  have : Finite ι := Finite.of_equiv _ (Equiv.sigmaFiberEquiv s)
  let := Fintype.ofFinite ι
  refine ⟨ι, inferInstance, s, fun i => a.inv ≫ cofanProj hc i ≫ (e i).inv,
    fun i => (e i).hom ≫ c.inj i ≫ a.hom, ?_⟩
  have hsum : ∑ i, cofanProj hc i ≫ c.inj i = 𝟙 c.pt := Cofan.IsColimit.hom_ext hc _ _ fun i => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [inj_cofanProj_ne_assoc hc hl.symm, zero_comp]
    · simp
  calc _ = a.inv ≫ (∑ i, cofanProj hc i ≫ c.inj i) ≫ a.hom := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by simp [hsum]

end

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular Cardinal.fact_isRegular_aleph0

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : Canon.TensorCat.{w, w, w + 1} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  {L : A.carrier ⥤ DrinfeldCenter C.carrier} [L.Monoidal]
  {R : B.carrier ⥤ DrinfeldCenter C.carrier} [R.Monoidal]
  {G : B.carrier ⥤ DrinfeldCenter D.carrier} [G.Monoidal]

/-- Every compact object of the centre centralising the second category is a retract of an image
of the first. -/
theorem exists_retract_of_centraliser
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η : CenteredStructure k R G M.carrier)
    (hsurj : ∀ y : D.carrier, ∃ b, Nonempty ((G.obj b).1 ≅ y))
    (hA : A.IsBraidedFusion)
    (hC : ∃ h : IsAbelianCategory C.carrier, letI := h.abelian
      IsIndMultifusionCategory k C.carrier)
    (hD : ∃ h : IsAbelianCategory D.carrier, letI := h.abelian
      IsIndFiniteSemisimple k D.carrier)
    (hff : ∀ a a' : A.carrier, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} a' →
      Function.Bijective fun f : a ⟶ a' => L.map f)
    (hadd : (L ⋙ DrinfeldCenter.forget C.carrier).Additive)
    (hLR : ∀ a b, ((R.obj b).2.β (L.obj a).1).hom ≫ ((L.obj a).2.β (R.obj b).1).hom = 𝟙 _)
    (hcard : Nat.card (SimpleClass D.carrier) ≤ Nat.card (SimpleClass A.carrier))
    (W : DrinfeldCenter C.carrier) (hWc : IsFinitelyPresentable.{w} W.1)
    (hW : ∀ b : B.carrier, ((R.obj b).2.β W.1).hom ≫
      (W.2.β (R.obj b).1).hom = 𝟙 _) :
    ∃ a : A.carrier, Nonempty (Retract W (L.obj a)) := by
  obtain ⟨iA, hfA⟩ := hA
  let _ := iA.abelian
  obtain ⟨iC, hC'⟩ := hC
  let _ := iC.abelian
  obtain ⟨iD, hD'⟩ := hD
  let _ := iD.abelian
  have hLadd : L.Additive := ⟨fun {x y f g} => DrinfeldCenter.hom_ext
    ((L ⋙ DrinfeldCenter.forget C.carrier).map_add (f := f) (g := g))⟩
  have hc : ∀ a : A.carrier, IsFinitelyPresentable.{w} a →
      IsFinitelyPresentable.{w} (L.obj a).1 := fun a ha => by
    let := (IsIndMultifusionCategory.hasDuals_of_compact (k := k) a ha).2.some
    let H := L ⋙ DrinfeldCenter.forget C.carrier
    let _ : HasLeftDual (H.obj aᘁ) :=
      { leftDual := H.obj a
        exact := mapExactPairing H a aᘁ }
    exact IsIndMultifusionCategory.isFinitelyPresentable_leftDual k (H.obj aᘁ)
  -- translations and the morphisms they induce
  let t : ∀ V : DrinfeldCenter C.carrier, Translation M V := fun V =>
    (nonempty_translation hT₁ hT₂ V).some
  have hex : ∀ {V V' : DrinfeldCenter C.carrier},
      (∀ b, ((R.obj b).2.β V.1).hom ≫ (V.2.β (R.obj b).1).hom = 𝟙 _) →
      (∀ b, ((R.obj b).2.β V'.1).hom ≫ (V'.2.β (R.obj b).1).hom =
        𝟙 _) →
      ∀ g : (t V).obj ⟶ (t V').obj, ∃ f : V ⟶ V', Induces T₁ (t V) (t V') g f.f :=
    fun hV hV' g => exists_induces η hT₁ (t _) (t _) hV hV' hsurj g
  have hzero : ∀ {V V' : DrinfeldCenter C.carrier},
      Induces T₁ (t V) (t V') 0 (0 : V.1 ⟶ V'.1) := fun {V V'} => by
    obtain ⟨f, hf⟩ : ∃ f : V.1 ⟶ V'.1, Induces T₁ (t V) (t V') ((0 : k) • 0) f := by
      by_cases h : ∃ g f, Induces T₁ (t V) (t V') g f
      · obtain ⟨g, f, hgf⟩ := h
        exact ⟨(0 : k) • f, by simpa using hgf.smul hT₁ (0 : k)⟩
      · refine ⟨0, fun m n => ?_⟩
        have := (hT₁.isCocontinuousBilinear.cocontinuousLinear_left m).additive
        have := (N.isCocontinuousLinear_left' n).additive
        have e : (0 : (t V).obj ⟶ (t V').obj) ⊵ₗ n = 0 :=
          (MonoidalLeftAction.actionRight D.carrier n).map_zero _ _
        change (0 : V.1 ⟶ V'.1) ▷ _ ≫ _ = _
        rw [smul_zero, e, CategoryTheory.Functor.map_zero, MonoidalPreadditive.zero_whiskerRight,
          zero_comp, comp_zero]
    have := hf.smul hT₁ (0 : k)
    simpa using this
  -- simple objects of `A` give the simple objects of `D`
  let d : SimpleClass A.carrier → D.carrier := fun s => (t (L.obj s.rep)).obj
  have hrep : ∀ s : SimpleClass A.carrier, IsFinitelyPresentable.{w} s.rep := fun s =>
    IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ inferInstance
  have hdh : ∀ s s' (g : d s ⟶ d s'), ∃ h : s.rep ⟶ s'.rep,
      Induces T₁ (t _) (t _) g (L.map h).f := fun s s' g => by
    obtain ⟨f, hf⟩ := hex (hLR _) (hLR _) g
    obtain ⟨h, rfl⟩ := (hff _ _ (hrep s) (hrep s')).2 f
    exact ⟨h, hf⟩
  have hd0 : ∀ s, 𝟙 (d s) ≠ 0 := fun s e => by
    have h := (Induces.id (T₁ := T₁) (t (L.obj s.rep))).eq hT₁ (e ▸ hzero)
    exact id_nonzero s.rep ((hff _ _ (hrep s) (hrep s)).1
      (DrinfeldCenter.hom_ext (by
        change (L.map _).f = (L.map _).f
        rw [L.map_id, L.map_zero]
        exact h)))
  have hds : ∀ s, Simple (d s) := fun s => simple_of_forall_idempotent k (hd0 s) fun g hg => by
    obtain ⟨h, hh⟩ := hdh s s g
    have h2 : h ≫ h = h := (hff _ _ (hrep s) (hrep s)).1 (DrinfeldCenter.hom_ext (by
      change (L.map (h ≫ h)).f = _
      rw [L.map_comp]
      exact ((hh.comp hh).eq hT₁ (hg.symm ▸ hh))))
    by_cases h0 : h = 0
    · subst h0
      exact .inl (hh.eq_left hT₁ hT₂ (by rw [L.map_zero]; exact hzero))
    · have := isIso_of_hom_simple h0
      obtain rfl : h = 𝟙 _ := by rw [← cancel_epi h, h2, Category.comp_id]
      exact .inr (hh.eq_left hT₁ hT₂ (by rw [L.map_id]; exact Induces.id _))
  let φ : SimpleClass A.carrier → SimpleClass D.carrier := fun s =>
    haveI := hds s
    SimpleClass.mk (d s)
  have hφ : Function.Injective φ := fun s s' e => by
    obtain ⟨i⟩ : Nonempty (d s ≅ d s') := Quotient.exact e
    obtain ⟨h, hh⟩ := hdh s s' i.hom
    by_cases h0 : h = 0
    · subst h0
      have := hds s
      exact absurd (show i.hom ≫ i.inv = 0 by
        rw [hh.eq_left hT₁ hT₂ (by rw [L.map_zero]; exact hzero)]; exact zero_comp)
        (by rw [i.hom_inv_id]; exact id_nonzero _)
    · have hi : IsIso h := isIso_of_hom_simple h0
      exact (Quotient.out_eq s).symm.trans ((Quotient.sound (s := simpleObjectSetoid A.carrier)
        ⟨@asIso _ _ _ _ h hi⟩).trans (Quotient.out_eq s'))
  have : Finite (SimpleClass A.carrier) := IsIndFiniteSemisimple.finite_simpleClass (k := k)
  have : Finite (SimpleClass D.carrier) := IsIndFiniteSemisimple.finite_simpleClass (k := k)
  have hall : ∀ S : D.carrier, Simple S → ∃ s, Nonempty (d s ≅ S) := fun S _ => by
    obtain ⟨s, hs⟩ := (hφ.bijective_of_nat_card_le hcard).2 (SimpleClass.mk S)
    exact ⟨s, Quotient.exact hs⟩
  -- the translation of `W` is a finite sum of these
  have hfin : ∀ s, Module.Finite k (d s ⟶ (t W).obj) := fun s => by
    have := hc _ (hrep s)
    have := IsIndFiniteSemisimple.finite_hom k (L.obj s.rep).1 W.1
    choose J hJ using hex (hLR s.rep) hW
    refine Module.Finite.of_injective
      ({ toFun := fun g => (J g).f
         map_add' := fun g g' => (hJ _).eq hT₁ ((hJ g).add hT₁ (hJ g'))
         map_smul' := fun r g => (hJ _).eq hT₁ ((hJ g).smul hT₁ r) } :
        (d s ⟶ (t W).obj) →ₗ[k] ((L.obj s.rep).1 ⟶ W.1)) fun g g' e => ?_
    exact (hJ g).eq_left hT₁ hT₂ ((show (J g).f = (J g').f from e) ▸ hJ g')
  obtain ⟨ι, _, s, p, q, hpq⟩ := exists_decomposition_of_finite_hom k d hall (t W).obj hfin
  choose P hP using fun i => hex hW (hLR (s i).rep) (p i)
  choose Q hQ using fun i => hex (hLR (s i).rep) hW (q i)
  have hsum : ∑ i, P i ≫ Q i = 𝟙 W := by
    have key : ∀ S : Finset ι,
        Induces T₁ (t W) (t W) (∑ i ∈ S, p i ≫ q i) (∑ i ∈ S, P i ≫ Q i).f := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using hzero
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact ((hP i).comp (hQ i)).add hT₁ ih
    exact DrinfeldCenter.hom_ext ((hpq ▸ key Finset.univ).eq hT₁ (Induces.id _))
  classical
  let b := fun i => (s i).rep
  have : HasBiproduct b := HasBiproduct.of_hasProduct b
  refine ⟨⨁ b, ⟨⟨∑ i, P i ≫ L.map (biproduct.ι b i), ∑ i, L.map (biproduct.π b i) ≫ Q i, ?_⟩⟩⟩
  rw [← hsum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Category.assoc, ← L.map_comp_assoc, biproduct.ι_π_self, L.map_id, Category.id_comp]
  · intro j _ hj
    simp [← L.map_comp_assoc, biproduct.ι_π_ne b hj.symm]
  · simp

end BraidedDualizability.Objects
