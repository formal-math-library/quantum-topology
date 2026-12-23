/-
The root lattice colour of PSU(n) is a handle slide colour.
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.CurlSum
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Modular
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.FullSubcategory
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelModularity
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightsIn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.BandSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveSimples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation

/-!
# The root lattice colour of `PSU(n)` is a Kirby colour

The images of the tilting modules with weights in the root lattice form a fusion subcategory of the
quotient by negligible morphisms, with the weights of the alcove in the root lattice as simple
objects.  The values of a framed link in the root lattice colour are its sums over colourings in
this category, which do not change when components are reversed or slid over one another.  For
`p` prime to `n` the values on the unknots framed `±1` are not zero, so it is a Kirby colour.

## Main results

* `Canon.colouringSum_eq_of_isHandleSlide`
* `Canon.CartanDatum.isHandleSlideColour_of_fusionCategory`
* `WRT.isHandleSlideColour_psuColour`
* `WRT.isKirbyColour_psuColour`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

/-- A finite family that splits an abelian category numbers its simple classes. -/
theorem IsSplittingFamily.exists_simpleClassEquiv {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] {ι : Type} {s : ι → C}
    (h : IsSplittingFamily k s) :
    ∃ e : ι ≃ SimpleClass C, ∀ a, Nonempty ((e a).rep ≅ s a) := by
  have hbij : Function.Bijective fun a => @SimpleClass.mk _ _ _ (s a) (h.simple a) := by
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · by_contra hne
      have := h.simple a
      have := h.simple b
      obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 hab
      exact h.id_ne_zero a (by rw [← e.hom_inv_id, h.eq_zero a b hne e.hom, zero_comp])
    · obtain ⟨X, hX, rfl⟩ := c.mk_surjective
      obtain ⟨a, ⟨e⟩⟩ := h.exists_iso_of_simple X
      have := h.simple a
      exact ⟨a, SimpleClass.mk_eq_mk_iff.2 ⟨e.symm⟩⟩
  refine ⟨Equiv.ofBijective _ hbij, fun a => ?_⟩
  have := h.simple a
  exact SimpleClass.rep_mk (s a)

open SlicedTangle in
/-- The weighted sum of a diagram over the objects numbering the simple classes, each in place of
its dual. -/
theorem sum_prod_qdim_mul_eval_rightDual {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)]
    [IsFusionCategory k C] {ι : Type} [Fintype ι] {s : ι → C} {e : ι ≃ SimpleClass C}
    (he : ∀ a, Nonempty ((e a).rep ≅ s a)) {M : ℕ}
    (d : SlicedTangle (Fin M) (NoCoupon (Fin M)) [] []) (hd : d.IsComponentLabelled)
    (hd' : (d.redirect _root_.id fun _ => true).IsComponentLabelled) :
    ∑ h : Fin M → ι, (∏ l, qdim k (s (h l))) * endScalar k (X := 𝟙_ C)
      (d.eval (fun l => ((s (h l))ᘁ : C)) (noCouponMap fun l => ((s (h l))ᘁ : C))) =
      colouringSum k C d hd := by
  rw [← colouringSum_redirect k C (fun _ => true) d hd hd', colouringSum]
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr e) _ _ fun h => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ => qdim_congr (he (h l)).some.symm)
    (congrArg _ ?_)
  exact (eval_redirect_of_iso _root_.id (fun _ => true) (F := fun l => ((s (h l))ᘁ : C))
    (F' := fun l => s (h l)) (fun _ => Iso.refl _) d).symm.trans (eval_closed_congr (fun l => (he (h l)).some.symm) _)

open SlicedTangle in
/-- A handle slide keeps the weighted sum of the colourings of the diagrams of a framed link in a
fusion category with a ribbon structure. -/
theorem colouringSum_eq_of_isHandleSlide {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)] [IsFusionCategory k C]
    {A B : SpatialFramedLink} (h : A.IsHandleSlide B) {m m' : ℕ}
    {dA : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    {dB : SlicedTangle (Fin m') (NoCoupon (Fin m')) [] []}
    (hA : dA.IsComponentLabelled) (hB : dB.IsComponentLabelled)
    (hA' : dA.linkDiagram.RepresentsFramed A) (hB' : dB.linkDiagram.RepresentsFramed B) :
    colouringSum k C dA hA = colouringSum k C dB hB := by
  cases nonempty_fintype (SimpleClass C)
  obtain ⟨A₁, B₁, hAA, hs, hBB⟩ := h
  obtain ⟨M, i, j, p, ρ, hAM, hb, hg, hbb, ⟨ht⟩, hM⟩ := hs.exists_braided_site
  obtain ⟨n, u, w, e, f, s, N, d, L, g, φ, hφ, hf, hlow, hup, hsz, hN, hd, hL, hfr, hLB⟩ :=
    ht.exists_word_of_isSlideAt hb hg hbb hM
  have hcard : L.numComponents = M.numComponents := by
    obtain ⟨e₀, -⟩ := hs
    obtain ⟨_, e₁, -⟩ := hAM
    obtain ⟨_, e₂, -⟩ := hLB
    exact Fin.equiv_iff_eq.1 ⟨e₂.trans (e₀.symm.trans e₁)⟩
  obtain ⟨d₁, h₁⟩ := A₁.exists_isNumberedDiagram
  obtain ⟨d₂, h₂⟩ := B₁.exists_isNumberedDiagram
  obtain ⟨dM, hdM⟩ := M.exists_isNumberedDiagram
  obtain ⟨dL, hdL⟩ := (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).exists_isNumberedDiagram
  rw [colouringSum_eq_of_isIsotopicUnoriented k C hA h₁.isComponentLabelled hAA hA'
      h₁.representsFramed,
    colouringSum_eq_of_isIsotopicUnoriented k C h₁.isComponentLabelled hdM.isComponentLabelled hAM
      h₁.representsFramed hdM.representsFramed,
    colouringSum_eq_of_slide (k := k) (C := C) ht.ne hf hlow hup hsz hN hd hL hfr hcard hdM
      hdM.isComponentLabelled hdL hdL.isComponentLabelled,
    colouringSum_eq_of_isIsotopicUnoriented k C hdL.isComponentLabelled h₂.isComponentLabelled hLB
      hdL.representsFramed h₂.representsFramed]
  exact colouringSum_eq_of_isIsotopicUnoriented k C h₂.isComponentLabelled hB hBB
    h₂.representsFramed hB'

namespace CartanDatum

open SlicedTangle BraidGroup BraidWord CableFormula LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : Colour I ℂ}
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [Finite (SimpleClass C)] [IsFusionCategory ℂ C]
  [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]

/-- **Handle slide colours from fusion categories.** Let the simple classes of a fusion category
with a ribbon structure be numbered by weights such that the coloured numbers of closed words are
their evaluations in the category with the dual objects. Then a colour supported by these weights
with their dimensions as coefficients is a handle slide colour. -/
theorem isHandleSlideColour_of_fusionCategory (hζ : D.IsFiniteType ∧ IsOfFinOrder ζ)
    {ι : Type} [Fintype ι] {s : ι → C} {e : ι ≃ SimpleClass C}
    (he : ∀ a, Nonempty ((e a).rep ≅ s a)) {wt : ι → I → ℕ} (hwt : Function.Injective wt)
    (hsupp : ∀ w ∈ Ω.support, ∃ a, wt a = w) (hdim : ∀ a, Ω (wt a) = qdim ℂ (s a))
    (heval : ∀ (n : ℕ) (M : ℕ) (w : BraidWord (n + 1)) (f : Fin (n + 1) → Fin M)
      (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        f ∘ Fin.rev) (h : Fin M → ι) (x : ℂ),
      IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
        (fun l => WeylModule D (D.quantumParameter ζ) (wt (h l))) (ofWord w) f x →
      x = endScalar ℂ (X := 𝟙_ C)
        ((closeUp (cutClosure (Coupon := NoCoupon (Fin M)) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev _root_.id)) hc)).eval (fun l => ((s (h l))ᘁ : C))
          (noCouponMap fun l => ((s (h l))ᘁ : C)))) :
    D.IsHandleSlideColour ζ Ω := by
  classical
  -- the value of a link with components is its weighted sum over colourings
  have key : ∀ (L : SpatialFramedLink) (x : ℂ), L.numComponents ≠ 0 →
      D.IsLinkColourValue ζ L (fun _ => Ω) x →
      ∀ (M : ℕ) (d : SlicedTangle (Fin M) (NoCoupon (Fin M)) [] [])
        (hd : d.IsComponentLabelled), d.linkDiagram.RepresentsFramed L →
      x = colouringSum ℂ C d hd := by
    rintro L x hL ⟨-, n, β, f, hl, -, value, hvalue, rfl⟩ M d hd hdL
    obtain _ | n := n
    · exact absurd (Nat.le_zero.1 (by
        simpa using Fintype.card_le_of_surjective f hl.surjective)) hL
    obtain ⟨w, rfl, hc, hnum⟩ := hl.exists_isNumberedDiagram
    rw [colouringSum_eq_of_representsFramed ℂ _ hd hnum.isComponentLabelled hdL
      hnum.representsFramed, ← sum_prod_qdim_mul_eval_rightDual he _ hnum.isComponentLabelled
        (hnum.redirect fun _ => true).isComponentLabelled]
    have hne : ∀ h : Fin L.numComponents → ι, (∏ l, qdim ℂ (s (h l))) ≠ 0 →
        ∀ l, wt (h l) ∈ Ω.support := fun h hh l => Finsupp.mem_support_iff.2 (by
      rw [hdim]
      exact Finset.prod_ne_zero_iff.1 hh l (Finset.mem_univ l))
    have hval : ∀ h : Fin L.numComponents → ι, (∀ l, wt (h l) ∈ Ω.support) →
        value (fun l => wt (h l)) = endScalar ℂ (X := 𝟙_ C)
          ((closeUp (cutClosure (Coupon := NoCoupon (Fin L.numComponents)) (f ∘ Fin.rev)
            (w.map (Prod.map Fin.rev _root_.id)) hc)).eval (fun l => ((s (h l))ᘁ : C))
            (noCouponMap fun l => ((s (h l))ᘁ : C))) := fun h hh =>
      heval _ _ w f hc h _ (hvalue _ (by
        simp only [Fintype.mem_piFinset]
        exact hh))
    symm
    refine Finset.sum_bij_ne_zero (fun h _ _ => fun l => wt (h l))
      (fun h _ hh => by
        simp only [Fintype.mem_piFinset]
        exact hne h (left_ne_zero_of_mul hh))
      (fun h _ _ h' _ _ e => funext fun l => hwt (congrFun e l)) (fun g hg hg0 => ?_)
      fun h _ hh => ?_
    · simp only [Fintype.mem_piFinset] at hg
      choose h hh using fun l => hsupp _ (hg l)
      obtain rfl : g = fun l => wt (h l) := funext fun l => (hh l).symm
      refine ⟨h, Finset.mem_univ _, ?_, rfl⟩
      rw [← hval h hg, Finset.prod_congr rfl fun l _ => (hdim (h l)).symm]
      exact hg0
    · rw [← hval h (hne h (left_ne_zero_of_mul hh))]
      exact congrArg (· * _) (Finset.prod_congr rfl fun l _ => (hdim (h l)).symm)
  refine ⟨hζ, fun L r x y hx hy => ?_, fun L L' x y h hx hy => ?_⟩
  · by_cases hL : L.numComponents = 0
    · have : IsEmpty (Fin L.numComponents) := by rw [hL]; infer_instance
      obtain rfl : r = fun _ => false := funext isEmptyElim
      rw [SpatialFramedLink.reverseComponents_false] at hy
      exact hx.unique hy
    obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
    obtain ⟨d', hd'⟩ := (L.reverseComponents r).exists_isNumberedDiagram
    rw [key L x hL hx _ d hd.isComponentLabelled hd.representsFramed,
      key (L.reverseComponents r) y hL hy _ d' hd'.isComponentLabelled hd'.representsFramed]
    exact colouringSum_eq_of_isIsotopicUnoriented ℂ _ _ _
      ⟨r, SpatialFramedLink.isIsotopic_refl _⟩ hd.representsFramed hd'.representsFramed
  · obtain ⟨A₁, B₁, ⟨_, eA, -⟩, ⟨e, i, -⟩, ⟨_, eB, -⟩⟩ := id h
    have hL : L.numComponents ≠ 0 := fun h0 => by
      exact (lt_of_lt_of_eq (Fin.pos (eA.symm i)) h0).false
    have hn : L'.numComponents = L.numComponents :=
      (Fin.equiv_iff_eq.1 ⟨(eA.trans e).trans eB⟩).symm
    obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
    obtain ⟨d', hd'⟩ := L'.exists_isNumberedDiagram
    rw [key L x hL hx _ d hd.isComponentLabelled hd.representsFramed,
      key L' y (hn ▸ hL) hy _ d' hd'.isComponentLabelled hd'.representsFramed]
    exact colouringSum_eq_of_isHandleSlide h _ _ hd.representsFramed hd'.representsFramed

end CartanDatum

end Canon

namespace Canon.CartanDatum

/-- The root lattice inside the weights is the range of the map from the lattice of the simple
roots. -/
theorem mem_rootWeights_iff_mem_range {I : Type*} [Fintype I] {D : CartanDatum I} {x : I → ℤ} :
    x ∈ D.rootWeights ↔ x ∈ LinearMap.range D.weightLattice.rootHom := by
  refine ⟨fun hx => ?_, ?_⟩
  · refine (AddSubgroup.closure_le
      (LinearMap.range D.weightLattice.rootHom).toAddSubgroup).2 ?_ hx
    rintro _ ⟨i, rfl⟩
    exact ⟨Finsupp.single i 1, by rw [RootDatum.rootHom_single, one_smul]⟩
  · rintro ⟨c, rfl⟩
    exact D.rootHom_mem_rootWeights c

end Canon.CartanDatum

namespace WRT

open Canon Canon.CartanDatum Canon.LusztigSpecialisation Canon.SlicedTangle Canon.CableFormula
  Canon.BraidWord

variable {m p : ℕ} [NeZero m]

/-- Above `n = m + 1` the colour of the root lattice is a handle slide colour. -/
theorem isHandleSlideColour_psuColour (hmp : m + 1 < p) :
    (Canon.CartanDatum.typeA m).IsHandleSlideColour
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p) := by
  classical
  set D := Canon.CartanDatum.typeA m with hDdef
  have hD : D.IsNormalisedSimple := TypeA.isNormalisedSimple
  have hfin := hD.1.1
  have hp0 : p ≠ 0 := by omega
  have hℓd : D.lacingNumber ∣ p := by rw [TypeA.lacingNumber_eq]; exact one_dvd _
  have hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ p := by
    rw [TypeA.lacingNumber_eq, TypeA.dualCoxeterNumber_eq]; omega
  set ζ := D.levelRoot p ^ D.weightDenominator with hζdef
  set s := D.levelRoot p with hsdef
  -- the quotient of tilting modules by negligible morphisms
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  obtain ⟨_, _, _, _, hβ', hθ'⟩ := exists_ribbonCategory_forall_word (ζ := ζ) (s := s) hfin rfl
  have hβ := hβ' word hword
  have hθ := hθ' word hword
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  obtain ⟨_, _, _, _, _, R, hmod, hfinQ⟩ :=
    exists_isModularCategory_levelQuotient (D := D) hD
      (κ := p) (by rw [TypeA.dualCoxeterNumber_eq]; omega)
      (s := s) (ζ := ζ) (by rw [hsdef, TypeA.lacingNumber_eq, one_mul]) rfl hword hβ hθ
  let : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
  let : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { R with }
  have : IsSemisimpleCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
    IsMultifusionCategory.toIsSemisimpleCategory ℂ
  have : HasFiniteBiproducts (tiltingModules D ζ).FullSubcategory :=
    tiltingModules_hasFiniteBiproducts (D := D) (ζ := ζ)
  let A := {a : Fin m → ℕ // (fun i => (a i : ℤ)) ∈ D.fundamentalAlcove p}
  let instA : Fintype A := (hD.1.finite_natCast_mem_fundamentalAlcove _).fintype
  have hA := fun a : A => isSimpleModule_weylModule_levelRoot hD hp0 a.2
  let T : A → (tiltingModules D ζ).FullSubcategory := fun a =>
    ⟨weylModuleObject D ζ hfin a.1, isTypeOne_weylModule D ζ a.1, (hA a).2.1⟩
  have hJ := isSplittingFamily_levelRoot hD hℓd hℓ hword hβ hθ T fun a => (hA a).2
  have hsph : IsAdditiveSpherical ℂ (tiltingModules D ζ).FullSubcategory := by
    rw [show (RibbonCategory.pivotalCategory :
        PivotalCategory (tiltingModules D ζ).FullSubcategory) = _ from
      pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl hβ hθ]
    exact tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hfin
  have : HasScalarEnd_o ℂ (𝟙_ (tiltingModules D ζ).FullSubcategory) := ⟨hsph.unit_bijective⟩
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  -- the weights of a Weyl module of the alcove are its highest weight modulo the root lattice
  let P : ObjectProperty (tiltingModules D ζ).FullSubcategory :=
    weightsIn D ζ (D.rootWeights : Set (Fin m → ℤ))
  have : P.IsMonoidal := weightsIn_isMonoidal D.rootWeights
  have hclass : ∀ (a : A) μ, weightSpace D ζ (T a).obj μ ≠ ⊥ →
      (fun i => (a.1 i : ℤ)) - μ ∈ D.rootWeights := fun a μ hμ => by
    obtain ⟨x, -, hx⟩ := (hA a).2.2.2.2.2 μ hμ
    rw [hx, add_sub_cancel_left]
    exact D.rootHom_mem_rootWeights x
  have hP : ∀ a : A, P (T a) ↔ (fun i => (a.1 i : ℤ)) ∈ D.rootWeights := fun a =>
    ⟨fun h => h _ (hA a).2.2.2.2.1,
      fun h μ hμ => by simpa using sub_mem h (hclass a μ hμ)⟩
  have horth : ∀ a X, P X → ¬ P (T a) → ∀ f : T a ⟶ X, f = 0 := fun a X hX ha f =>
    hom_eq_zero_of_weightsIn (fun μ hμ => by
      by_contra h
      exact ha ((hP a).2 (by simpa using add_mem (hclass a μ h) hμ))) hX f
  -- the fusion subcategory of the root lattice
  let S := NegligibleQuotient.imageSubcategory (k := ℂ) P hJ
    (fun _ _ f h => weightsIn_biproduct _ f h) horth fun _ h => weightsIn_rightDual _ h
  have hS : Canon.IsSplittingFamily ℂ _ :=
    NegligibleQuotient.isSplittingFamily_imageSubcategory (k := ℂ) P hJ
      (fun _ _ f h => weightsIn_biproduct _ f h) horth fun _ h => weightsIn_rightDual _ h
  have : IsFusionCategory ℂ S.prop.FullSubcategory := S.isFusionCategory ℂ
  have : Finite (SimpleClass S.prop.FullSubcategory) :=
    IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let obj : {a : A // P (T a)} → S.prop.FullSubcategory := fun a =>
    ⟨F.obj (T a.1), T a.1, a.2, ⟨Iso.refl _⟩⟩
  have hobj : Canon.IsSplittingFamily ℂ obj := hS
  -- the simple classes are the weights of the alcove in the root lattice
  obtain ⟨E, hrep⟩ := hobj.exists_simpleClassEquiv
  have : ∀ c : SimpleClass S.prop.FullSubcategory, HasScalarEnd_o ℂ c.rep := fun c => by
    have := fun X Y : S.prop.FullSubcategory =>
      IsMultifusionCategory.finiteDimensional_hom (k := ℂ) X Y
    exact HasScalarEnd_o.of_finrank ℂ (finrank_endomorphism_simple_eq_one ℂ c.rep)
  have : F.Linear ℂ := NegligibleQuotient.functor_linear _
  have hι : IsRibbonFunctor S.prop.ι :=
    ⟨fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm, fun _ => rfl⟩
  have hζ' := hfin.quantumParameter_kirbyLevelRoot p
  have hq' := hfin.rMatrixRoot_kirbyLevelRoot p
  have hdim : ∀ a : {a : A // P (T a)}, psuColour m p a.1.1 = qdim ℂ (obj a) := fun a => by
    have step : ∀ z : ℂˣ, z = ζ → D.weylQuantumDimension z a.1.1 = qdim ℂ (F.obj (T a.1)) := by
      rintro _ rfl
      exact ((NegligibleQuotient.qdim_functor_obj (k := ℂ) (T a.1)).trans
        (qdim_eq_trace_pivotalElement (tiltingModules D ζ) hfin (hβ _ _) (hθ (T a.1)))).symm
    rw [qdim_fullSubcategory ℂ S, psuColour_apply hmp,
      if_pos ⟨a.1.2, mem_rootWeights_iff_mem_range.1 ((hP a.1).1 a.2)⟩]
    exact step _ hζ'
  refine isHandleSlideColour_of_fusionCategory
    ⟨hfin, isOfFinOrder_kirbyLevelRoot hfin.connectionIndex_pos.ne' hp0⟩ hrep
    (wt := fun a => a.1.1) (fun a b e => Subtype.ext (Subtype.ext e)) (fun w hw => ?_) hdim
    fun n M w f hc h x hx => ?_
  · rw [Finsupp.mem_support_iff, psuColour_apply hmp, ite_ne_right_iff] at hw
    exact ⟨⟨⟨w, hw.1.1⟩, (hP _).2 (mem_rootWeights_iff_mem_range.2 hw.1.2)⟩, rfl⟩
  · refine (show ∀ (z t : ℂˣ), z = ζ → t = s → IsColouredInvariant D z t
        (fun l => WeylModule D z (h l).1.1) (BraidGroup.ofWord w) f x → x = _ from ?_)
      _ _ hζ' hq' hx
    rintro _ _ rfl rfl hx
    rw [hx.eq_endScalar_closeUp_quotient (X := fun l => T (h l).1) hfin hβ hθ hc,
      BraidLine.eval_closeUp_cutClosure_ofFn, BraidLine.eval_closeUp_cutClosure_ofFn]
    exact BraidLine.endScalar_catTrace_act_map hι (fun l => ((obj (h l))ᘁ))
      ((BraidLine.top_ofFn_natLetters _ _).trans (congrArg List.ofFn hc))

/-- Above `n = m + 1` and prime to it the colour of the root lattice is a Kirby colour. -/
theorem isKirbyColour_psuColour (hmp : m + 1 < p) (hp : p.Coprime (m + 1)) :
    (Canon.CartanDatum.typeA m).IsKirbyColour
      ((Canon.CartanDatum.typeA m).kirbyLevelRoot p) (psuColour m p) :=
  ⟨isHandleSlideColour_psuColour hmp, exists_curlValue_psuColour_ne_zero hmp hp⟩

end WRT

end
