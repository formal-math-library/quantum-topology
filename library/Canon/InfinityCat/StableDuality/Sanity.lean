import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.InfinityCat.StableDuality
import Canon.InfinityCat.StableTensorProduct.Sanity
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.RelationContraction
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.UnitorTensorProduct
import Canon.Lemmas.InfinityCat.ZeroUnitor

/-!
# Tests for duality of presentable stable infinity-categories

Spectra are their own dual by their action on themselves, and so is the zero infinity-category.  The
notion is symmetric, passes to equivalent infinity-categories and does not depend on the tensor
product and the actions that are taken.  A duality pairs no object but zero to zero with every
object, so the zero pairing of spectra with themselves is none.  The triangle identities alone are
tested on subsets: the pairing "meet" and the diagonal satisfy them, and so do the pairing along any
bijection and the graph of its inverse, while the empty relation, a retraction, and the diagonal
with a coarser pairing do not.  That compactly generated categories have a dual is
Gaitsgory–Rozenblyum 7.3.2.
-/

namespace InfinityCat.StableDualitySanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (spectra omegaInfinity)
open StableTensorProductSanity (isHomInitial_of_areNaturallyEquivalent)

universe w u

section Relations

open Relations

variable {α β : Type}

theorem comp_image (r : β → α → Prop) :
    (prodSets α β ▷ nerve (Set α)) ≫ image r = contractLeft (act α) (pairing r) :=
  nerve_hom_ext_of_vertices fun _ => nerveEquiv.injective (Set.ext fun _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj.2, h⟩, hj.1⟩, fun ⟨⟨j, hj, h⟩, hi⟩ => ⟨j, ⟨hi, hj⟩, h⟩⟩)

theorem comp_preimage (r : β → α → Prop) :
    (prodSets α β ▷ nerve (Set β)) ≫ preimage r = contractRight (act β) (pairing r) :=
  nerve_hom_ext_of_vertices fun _ => nerveEquiv.injective (Set.ext fun _ =>
    ⟨fun ⟨i, hi, b, hb, h⟩ => ⟨⟨b, hb, i, hi.1, h⟩, hi.2⟩,
      fun ⟨⟨b, hb, i, hi, h⟩, hj⟩ => ⟨i, ⟨hi, hj⟩, b, hb, h⟩⟩)

/-- The pairing along a bijection and the graph of its inverse satisfy the triangle
identities. -/
theorem hasTriangleIdentities_equiv (σ : α ≃ β) :
    HasTriangleIdentities.{0} (prodSets α β) (act α) (act β) (pairing fun b a => b = σ a)
      (nerveEquiv.symm (Set.range fun a => (a, σ a))) := by
  refine ⟨⟨image _, preservesColimits_image _,
    (congrArg (AreNaturallyEquivalent · _) (comp_image _)).mpr (areNaturallyEquivalent_refl _), ?_⟩,
    preimage _, preservesColimits_preimage _,
    (congrArg (AreNaturallyEquivalent · _) (comp_preimage _)).mpr (areNaturallyEquivalent_refl _),
    ?_⟩
  · refine (congrArg (fun g => AreNaturallyEquivalent g (𝟙 _))
      (nerve_hom_ext_of_vertices ?_)).mpr (areNaturallyEquivalent_refl (𝟙 _))
    exact fun X => nerveEquiv.injective (Set.ext fun i =>
        ⟨fun ⟨j, ⟨k, hk⟩, a, ha, he⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hk
            rwa [σ.injective (he : σ k = σ a)],
          fun hi => ⟨σ i, ⟨i, rfl⟩, i, hi, rfl⟩⟩)
  · refine (congrArg (fun g => AreNaturallyEquivalent g (𝟙 _))
      (nerve_hom_ext_of_vertices ?_)).mpr (areNaturallyEquivalent_refl (𝟙 _))
    exact fun Y => nerveEquiv.injective (Set.ext fun j =>
        ⟨fun ⟨i, ⟨k, hk⟩, b, hb, he⟩ => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hk
            rwa [(he : b = σ k).symm],
          fun hj => ⟨σ.symm j, ⟨σ.symm j, congrArg _ (σ.apply_symm_apply j)⟩, j, hj,
            (σ.apply_symm_apply j).symm⟩⟩)

/-- At a rectangle the first identity is an equation of subsets. -/
theorem contractLeft_eq_self {r : β → α → Prop} {u : (nerve (Set (α × β))) _⦋0⦌}
    (h : HasTriangleIdentities.{0} (prodSets α β) (act α) (act β) (pairing r) u)
    (X : Set α) (Y : Set β) (hu : nerveEquiv u = X ×ˢ Y) (c : Set α) :
    {i | (∃ b ∈ Y, ∃ a ∈ c, r b a) ∧ i ∈ X} = c := by
  obtain ⟨⟨Q, -, hP, hi⟩, -⟩ := h
  obtain rfl : u = (prodSets α β).app (op ⦋0⦌) (nerveEquiv.symm X, nerveEquiv.symm Y) :=
    nerveEquiv.injective hu
  have h₁ : nerveEquiv (Q.app (op ⦋0⦌) ((prodSets α β).app (op ⦋0⦌)
      (nerveEquiv.symm X, nerveEquiv.symm Y), nerveEquiv.symm c)) =
        {i | (∃ b ∈ Y, ∃ a ∈ c, r b a) ∧ i ∈ X} :=
    congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
      ((nerveEquiv.symm X, nerveEquiv.symm Y), nerveEquiv.symm c)))
      (eq_of_areNaturallyEquivalent hP)
  refine h₁.symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm c)))
    (eq_of_areNaturallyEquivalent hi))
  exact (congrArg (fun z => nerveEquiv (Q.app (op ⦋0⦌) (z, nerveEquiv.symm c)))
    (MapSpace.const_app_vertex (X := nerve (Set α)) _ (nerveEquiv.symm c))).symm

/-- At a rectangle the second identity is an equation of subsets. -/
theorem contractRight_eq_self {r : β → α → Prop} {u : (nerve (Set (α × β))) _⦋0⦌}
    (h : HasTriangleIdentities.{0} (prodSets α β) (act α) (act β) (pairing r) u)
    (X : Set α) (Y : Set β) (hu : nerveEquiv u = X ×ˢ Y) (d : Set β) :
    {j | (∃ b ∈ d, ∃ a ∈ X, r b a) ∧ j ∈ Y} = d := by
  obtain ⟨-, Q, -, hP, hi⟩ := h
  obtain rfl : u = (prodSets α β).app (op ⦋0⦌) (nerveEquiv.symm X, nerveEquiv.symm Y) :=
    nerveEquiv.injective hu
  have h₁ : nerveEquiv (Q.app (op ⦋0⦌) ((prodSets α β).app (op ⦋0⦌)
      (nerveEquiv.symm X, nerveEquiv.symm Y), nerveEquiv.symm d)) =
        {j | (∃ b ∈ d, ∃ a ∈ X, r b a) ∧ j ∈ Y} :=
    congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌)
      ((nerveEquiv.symm X, nerveEquiv.symm Y), nerveEquiv.symm d)))
      (eq_of_areNaturallyEquivalent hP)
  refine h₁.symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun f => nerveEquiv (f.app (op ⦋0⦌) (nerveEquiv.symm d)))
    (eq_of_areNaturallyEquivalent hi))
  exact (congrArg (fun z => nerveEquiv (Q.app (op ⦋0⦌) (z, nerveEquiv.symm d)))
    (MapSpace.const_app_vertex (X := nerve (Set β)) _ (nerveEquiv.symm d))).symm

/-- The empty relation is no coevaluation. -/
theorem not_hasTriangleIdentities_empty :
    ¬ HasTriangleIdentities.{0} (prodSets Unit Unit) (act Unit) (act Unit)
      (pairing fun _ _ => True) (nerveEquiv.symm ∅) := fun h => by
  have e := contractLeft_eq_self h ∅ ∅
    ((Equiv.apply_symm_apply _ _).trans Set.empty_prod.symm) Set.univ
  exact ((Set.ext_iff.1 e ()).2 trivial).2

/-- A retraction satisfies the first identity alone. -/
theorem not_hasTriangleIdentities_retraction :
    ¬ HasTriangleIdentities.{0} (prodSets Unit Bool) (act Unit) (act Bool)
      (pairing fun b _ => b = true) (nerveEquiv.symm (({()} : Set Unit) ×ˢ ({true} : Set Bool))) :=
  fun h => by
  have e := contractRight_eq_self h {()} {true} (Equiv.apply_symm_apply _ _) Set.univ
  exact Bool.false_ne_true ((Set.ext_iff.1 e false).2 trivial).2

/-- A pairing that sees only whole sets is no evaluation for the diagonal. -/
theorem not_hasTriangleIdentities_coarse {f : Set Bool → Set Bool → Prop}
    (hf : Monotone fun z : Set Bool × Set Bool => f z.1 z.2)
    (h₁ : ∀ i, ¬ f {i} {true}) :
    ¬ HasTriangleIdentities.{0} (prodSets Bool Bool) (act Bool) (act Bool) (pairNerve hf)
      (nerveEquiv.symm (Set.range fun i : Bool => (i, i))) := by
  rintro ⟨⟨Q, ⟨hQ, -⟩, hP, hi⟩, -⟩
  let c : (nerve (Set Bool)) _⦋0⦌ := nerveEquiv.symm {true}
  have hl := (FoundationsSanity.preservesSmallColimits_nerve_iff _).1 (hQ c)
    (Set.range fun i : Bool => ({i} : Set Bool) ×ˢ ({i} : Set Bool))
    (Set.range fun i : Bool => (i, i)) inferInstance ?_
  · have hq : ∀ R : Set (Bool × Bool),
        nerveEquiv ((lift (𝟙 _) (SSet.const c) ≫ Q).app (op ⦋0⦌) (nerveEquiv.symm R)) =
          nerveEquiv (Q.app (op ⦋0⦌) (nerveEquiv.symm R, c)) := fun R =>
      congrArg (fun z => nerveEquiv (Q.app (op ⦋0⦌) (nerveEquiv.symm R, z)))
        (MapSpace.const_app_vertex (X := nerve (Set (Bool × Bool))) c (nerveEquiv.symm R))
    have h₂ : nerveEquiv (Q.app (op ⦋0⦌)
        (nerveEquiv.symm (Set.range fun i : Bool => (i, i)), c)) = {true} :=
      (congrArg (fun z => nerveEquiv (Q.app (op ⦋0⦌) (z, c)))
        (MapSpace.const_app_vertex (X := nerve (Set Bool)) _ c)).symm.trans
        ((congrArg (fun g => nerveEquiv (g.app (op ⦋0⦌) c))
          (eq_of_areNaturallyEquivalent hi)).trans (Equiv.apply_symm_apply _ _))
    have hsub : ({true} : Set Bool) ⊆ ∅ := by
      refine h₂.ge.trans ((hq _).ge.trans (hl.2 ?_))
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine (hq _).le.trans ?_
      have h₄ : nerveEquiv (Q.app (op ⦋0⦌) (nerveEquiv.symm (({i} : Set Bool) ×ˢ {i}), c)) =
          {j | f {i} {true} ∧ j ∈ ({i} : Set Bool)} := by
        have e : nerveEquiv.symm (({i} : Set Bool) ×ˢ ({i} : Set Bool)) =
            (prodSets Bool Bool).app (op ⦋0⦌) (nerveEquiv.symm {i}, nerveEquiv.symm {i}) :=
          nerveEquiv.injective (Equiv.apply_symm_apply _ _)
        exact (congrArg (fun z => nerveEquiv (Q.app (op ⦋0⦌) (z, c))) e).trans
          (congrArg (fun g => nerveEquiv (g.app (op ⦋0⦌)
            ((nerveEquiv.symm {i}, nerveEquiv.symm {i}), c))) (eq_of_areNaturallyEquivalent hP))
      exact h₄.le.trans fun j hj => (h₁ i hj.1).elim
    exact (hsub rfl).elim
  · refine ⟨?_, fun t ht p ⟨i, hp⟩ => hp ▸ ht ⟨i, rfl⟩ ⟨rfl, rfl⟩⟩
    rintro _ ⟨i, rfl⟩ p ⟨hp₁, hp₂⟩
    exact ⟨i, Prod.ext hp₁.symm hp₂.symm⟩

theorem monotone_wholeSets : Monotone fun z : Set Bool × Set Bool =>
    (z.1.Nonempty ∧ z.2.Nonempty) ∧ (z.1 = Set.univ ∨ z.2 = Set.univ) :=
  fun _ _ h ⟨⟨a, b⟩, c⟩ => ⟨⟨a.mono h.1, b.mono h.2⟩,
    c.imp (fun e => Set.univ_subset_iff.1 (e.ge.trans h.1))
      fun e => Set.univ_subset_iff.1 (e.ge.trans h.2)⟩

/-- The pairing "both nonempty and one of them whole" is no evaluation for the diagonal. -/
theorem not_hasTriangleIdentities_wholeSets :
    ¬ HasTriangleIdentities.{0} (prodSets Bool Bool) (act Bool) (act Bool)
      (pairNerve (f := fun Y X : Set Bool =>
        (Y.Nonempty ∧ X.Nonempty) ∧ (Y = Set.univ ∨ X = Set.univ)) monotone_wholeSets)
      (nerveEquiv.symm (Set.range fun i : Bool => (i, i))) := by
  refine not_hasTriangleIdentities_coarse _ fun i hi => ?_
  have key : ∀ b : Bool, ({b} : Set Bool) ≠ Set.univ := fun b e =>
    Bool.not_ne_self b (e.ge (Set.mem_univ (!b)))
  exact hi.2.elim (key i) (key true)

end Relations

/-! ### The pairing -/

/-- Colimit-preserving functors out of a tensor product are naturally equivalent when their
restrictions along the exterior product are. -/
theorem areNaturallyEquivalent_of_restriction {C D T E : SSet.{u}} [hE : E.Quasicategory]
    {P : C ⊗ D ⟶ T} (hP : IsStableTensorProduct.{w} P) (hEp : IsPresentable.{w} E)
    (hEs : IsStableCategory E) {f g : T ⟶ E} (hf : SSet.PreservesSmallColimits.{w} f)
    (hg : SSet.PreservesSmallColimits.{w} g) (h : AreNaturallyEquivalent (P ≫ f) (P ≫ g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨⟨hT, -⟩, -, -, hU⟩ := hP
  obtain ⟨R, hR, hqX, hqY, G, hRG, -⟩ := hU E hE hEp hEs
  let a : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T E f, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff f).2 hf⟩
  let b : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv T E g, (PresentableTensorProductSanity.mem_cocontinuousFunctors_iff g).2 hg⟩
  have ha : (R.app (op ⦋0⦌) a).1 = homVertexEquiv _ E (P ≫ f) :=
    by
      have hx := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) a
      exact hx.trans (PresentableTensorProductSanity.app_pre_vertex P f)
  have hb : (R.app (op ⦋0⦌) b).1 = homVertexEquiv _ E (P ≫ g) :=
    by
      have hx := ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) b
      exact hx.trans (PresentableTensorProductSanity.app_pre_vertex P g)
  obtain ⟨k⟩ : SSet.VertexIso _ (R.app _ a) (R.app _ b) := vertexIso_fullSubcomplex
    (by rw [ha, hb]; exact areNaturallyEquivalent_iff_vertexIso.1 h)
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent hRG a
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hRG b
  exact areNaturallyEquivalent_iff_vertexIso.2
    ⟨(hoFunctor.map (cocontinuousFunctors.{w} T E).ι).toFunctor.mapIso
      (i ≪≫ (hoFunctor.map G).toFunctor.mapIso k ≪≫ j.symm)⟩

/-- **The zero category.**  A pairing of two copies of the zero category into spectra is a duality
exactly when its value is the zero spectrum. -/
theorem isStableDuality_zero_iff {S : spectra.{w} _⦋0⦌} (hS : IsSphereSpectrum S)
    (y : spectra.{w} _⦋0⦌) :
    IsStableDuality.{w} S
        (SSet.const y : nerve PUnit.{w + 2} ⊗ nerve PUnit.{w + 2} ⟶ spectra.{w}) ↔
      IsHomInitial spectra.{w} y := by
  have : Quasicategory spectra.{w} := InfinityFoundations.quasicategory_spectra
  refine ⟨fun h => ?_, fun hy => ⟨⟨fun _ => ?_, fun _ => ?_⟩, nerve PUnit, fst _ _,
    snd _ _, fst _ _, snd _ _, fst _ _, nerveEquiv.symm PUnit.unit,
    ZeroCategory.isStableTensorProduct, ZeroCategory.isUnitor hS, ZeroCategory.isUnitor hS, ?_⟩⟩
  · have := isHomInitial_app_of_preservesSmallColimits (h.1.1 (nerveEquiv.symm PUnit.unit))
      (isZeroVertex_of_isTerminal ZeroCategory.isTerminalPoint (nerveEquiv.symm PUnit.unit)).1
    rw [comp_const] at this
    exact (SSet.const_app_vertex (Z := nerve PUnit.{w + 2}) y _) ▸ this
  · rw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial hy
  · rw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial hy
  · refine ⟨⟨snd _ _, ZeroCategory.preservesColimitsInEachVariable _, ?_, ?_⟩,
      snd _ _, ZeroCategory.preservesColimitsInEachVariable _, ?_, ?_⟩ <;>
      exact (congrArg (AreNaturallyEquivalent · _) (ZeroCategory.isTerminalPoint.hom_ext _ _)).mpr
        (areNaturallyEquivalent_refl _)

/-- The triangle identities are symmetric in the two categories. -/
theorem hasTriangleIdentities_braiding {U C D T : SSet.{u}} {P : C ⊗ D ⟶ T} {aC : U ⊗ C ⟶ C}
    {aD : U ⊗ D ⟶ D} {e : D ⊗ C ⟶ U} {t : T _⦋0⦌} (h : HasTriangleIdentities.{w} P aC aD e t) :
    HasTriangleIdentities.{w} ((β_ D C).hom ≫ P) aD aC ((β_ C D).hom ≫ e) t := by
  obtain ⟨⟨Q, hQ, h₁, h₂⟩, Q', hQ', h₁', h₂'⟩ := h
  refine ⟨⟨Q', hQ', ?_, h₂'⟩, Q, hQ, ?_, h₂⟩
  · have := h₁'.comp_left ((β_ D C).hom ▷ D)
    rwa [← Category.assoc, ← comp_whiskerRight] at this
  · have := h₁.comp_left ((β_ D C).hom ▷ C)
    rwa [← Category.assoc, ← comp_whiskerRight] at this

/-- **Duality is symmetric**: with its variables exchanged a duality between `C` and `D` is one
between `D` and `C`. -/
theorem isStableDuality_braiding {C D : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    {e : C ⊗ D ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) :
    IsStableDuality.{w} S ((β_ D C).hom ≫ e) := by
  obtain ⟨he, T, P, aD, ηD, aC, ηC, x, hP, haD, haC, ht⟩ := h
  exact ⟨StableTensorProductSanity.preservesColimitsInEachVariable_braiding_iff.2 he, T, _, aC, ηC,
    aD, ηD, x, StableTensorProductSanity.isStableTensorProduct_braiding hP, haC, haD,
    hasTriangleIdentities_braiding ht⟩

/-- **Example.**  There is a sphere spectrum, and with it the zero infinity-category is its own dual
by a pairing into spectra. -/
theorem exists_isStableDuality_zero : ∃ (S : spectra.{w} _⦋0⦌)
    (e : nerve PUnit.{w + 2} ⊗ nerve PUnit.{w + 2} ⟶ spectra.{w}), IsStableDuality.{w} S e := by
  obtain ⟨L, -, hL⟩ := exists_isSuspensionSpectrumFunctor_isLeftAdjoint.{w}
  obtain ⟨z, hz⟩ := FoundationalLemmas.StableSpectra.isStableCategory.{w}.exists_zero
  exact ⟨_, _, (isStableDuality_zero_iff (isSphereSpectrum_app_point hL) z).2 hz.1⟩

/-- A tensor product composed with an equivalence in one variable is one. -/
theorem isStableTensorProduct_whiskerRight_comp {X X' Y T : SSet.{u}} [Quasicategory Y]
    {P : X ⊗ Y ⟶ T} (hP : IsStableTensorProduct.{w} P) {f : X' ⟶ X} (hf : IsEquivalence f) :
    IsStableTensorProduct.{w} (f ▷ Y ≫ P) := by
  obtain ⟨hX', hX, g, h₁, h₂⟩ := id hf
  have hg : IsEquivalence g := ⟨hX, hX', f, h₂.symm, h₁.symm⟩
  refine ⟨hP.1, hP.2.1, hP.2.2.1.whiskerRight_comp hf.preservesSmallColimits,
    fun E hE hEp hEs => ?_⟩
  obtain ⟨R, hR, hRe⟩ := hP.2.2.2 E hE hEp hEs
  have hpre : IsEquivalence ((MonoidalClosed.pre (f ▷ Y)).app E) := by
    refine ⟨inferInstance, inferInstance, (MonoidalClosed.pre (g ▷ Y)).app E, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← comp_whiskerRight]
      simpa using ((h₂.whiskerRight Y).pre (E := E)).symm
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← comp_whiskerRight]
      simpa using ((h₁.whiskerRight Y).pre (E := E)).symm
  have hcol : ∀ {Z : SSet.{u}} [Quasicategory Z] {G G' : Z ⊗ Y ⟶ E}, AreNaturallyEquivalent G G' →
      PreservesColimitsInEachVariable.{w} G → PreservesColimitsInEachVariable.{w} G' :=
    fun e hG => ⟨fun y => preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hEp.hasColimitsOfShape hK) (hG.1 y) (e.comp_left _),
      fun x => preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hEp.hasColimitsOfShape hK) (hG.2 x) (e.comp_left _)⟩
  have hf' : ∀ x : ((ihom (X ⊗ Y)).obj E) _⦋0⦌,
      x ∈ {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (X ⊗ Y) E).symm x)} ↔
        ((MonoidalClosed.pre (f ▷ Y)).app E).app _ x ∈
          {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (X' ⊗ Y) E).symm x)} := by
    intro x
    obtain ⟨G, rfl⟩ := (homVertexEquiv _ E).surjective x
    change PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm (homVertexEquiv _ E G)) ↔
      PreservesColimitsInEachVariable.{w} ((homVertexEquiv _ E).symm
        (homVertexEquiv _ E (f ▷ Y ≫ G)))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine ⟨fun h => h.whiskerRight_comp hf.preservesSmallColimits, fun h => ?_⟩
    have := h.whiskerRight_comp hg.preservesSmallColimits
    rw [← Category.assoc, ← comp_whiskerRight] at this
    exact hcol (by simpa using (h₂.whiskerRight Y).comp_right G) this
  obtain ⟨K, hK, hKe⟩ := exists_isEquivalence_restrict_of_iff hpre hf'
    fun a b hab ha => hcol (areNaturallyEquivalent_iff_vertexIso.2 (by
      simpa only [Equiv.apply_symm_apply] using hab)) ha
  refine ⟨R ≫ K, (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) hK).trans ?_), hRe.comp hKe⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR).trans ?_)
  rw [Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]

/-- A category equivalent to a dual of `C` is one. -/
theorem isStableDuality_whiskerLeft_comp {C D D' : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    {e : C ⊗ D ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) {f : D' ⟶ D} (hf : IsEquivalence f) :
    IsStableDuality.{w} S (C ◁ f ≫ e) := by
  obtain ⟨he, T, P, aD, ηD, aC, ηC, x, hP, haD, haC, ⟨Q, hQ, h₁, h₂⟩, Q', hQ', h₁', h₂'⟩ := h
  obtain ⟨hC, -⟩ := haC.2.2.2.1
  obtain ⟨hD, hDp⟩ := haD.2.2.2.1
  obtain ⟨hD', -, g, hfg, hgf⟩ := id hf
  have hg : IsEquivalence g := ⟨hD, hD', f, hgf.symm, hfg.symm⟩
  have hcol : ∀ {U Z : SSet.{w + 1}} {G : U ⊗ D ⟶ Z}, PreservesColimitsInEachVariable.{w} G →
      PreservesColimitsInEachVariable.{w} (U ◁ f ≫ G) := fun {U Z G} hG => by
    refine ⟨fun y => ?_, fun x => ?_⟩
    · rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact hG.1 _
    · have hx : lift (SSet.const x) (𝟙 D') ≫ U ◁ f ≫ G = f ≫ lift (SSet.const x) (𝟙 D) ≫ G := rfl
      rw [hx]
      exact PresentableObj.preservesSmallColimits_comp hf.preservesSmallColimits (hG.2 x)
  have hunit : ∀ {U : SSet.{w + 1}} {G : U ⊗ D ⟶ D} {s : U _⦋0⦌},
      AreNaturallyEquivalent (lift (SSet.const s) (𝟙 D) ≫ G) (𝟙 D) →
        AreNaturallyEquivalent (lift (SSet.const s) (𝟙 D') ≫ U ◁ f ≫ G ≫ g) (𝟙 D') :=
    fun hG => ((hG.comp_left f).comp_right g).trans (by simpa using hfg.symm)
  obtain ⟨η, hη⟩ := hunit (s := S) ⟨ηD, haD.2.1⟩
  exact ⟨hcol he, T, f ▷ C ≫ P, spectra ◁ f ≫ aD ≫ g, η, aC, ηC, x,
    isStableTensorProduct_whiskerRight_comp hP hf,
    ⟨hcol (haD.1.comp hg.preservesSmallColimits), hη, haD.2.2.1, ⟨hD', hg.isPresentable_iff.1 hDp⟩,
      isStableCategory_of_isEquivalence hg haD.2.2.2.2⟩, haC,
    ⟨T ◁ f ≫ Q ≫ g, hcol (hQ.comp hg.preservesSmallColimits),
      (h₁.comp_left (f ▷ C ⊗ₘ f)).comp_right g, hunit h₂⟩, Q', hQ', h₁'.comp_left (f ▷ C ▷ C), h₂'⟩

/-- **Duality does not depend on the models**: categories equivalent to two categories in duality
are in duality. -/
theorem isStableDuality_of_isEquivalence {C C' D D' : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    {e : C ⊗ D ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) {f : C' ⟶ C} (hf : IsEquivalence f)
    {g : D' ⟶ D} (hg : IsEquivalence g) : IsStableDuality.{w} S ((f ⊗ₘ g) ≫ e) :=
  isStableDuality_whiskerLeft_comp (isStableDuality_braiding
    (isStableDuality_whiskerLeft_comp (isStableDuality_braiding h) hf)) hg

/-- **Example.**  The zero category with one object is dual to the zero category with two isomorphic
objects, so categories in duality need not be isomorphic. -/
theorem exists_isStableDuality_not_iso : ∃ (S : spectra.{w} _⦋0⦌) (D : SSet.{w + 1})
    (e : nerve PUnit.{w + 2} ⊗ D ⟶ spectra.{w}),
      IsStableDuality.{w} S e ∧ IsEmpty (nerve PUnit.{w + 2} ≅ D) := by
  obtain ⟨S, e, h⟩ := exists_isStableDuality_zero.{w}
  have hD := StableTensorProductSanity.trivialFibrations_toUnit_indiscrete (ULift.up.{w + 1} true)
  let f : nerve (Codiscrete (ULift.{w + 1} Bool)) ⟶ nerve PUnit.{w + 2} :=
    ZeroCategory.isTerminalPoint.from _
  have hf : IsEquivalence f := ⟨inferInstance, inferInstance, SSet.const (nerveEquiv.symm ⟨⟨true⟩⟩),
    areNaturallyEquivalent_of_comp_eq hD (toUnit_unique _ _),
    (congrArg (AreNaturallyEquivalent · _) (ZeroCategory.isTerminalPoint.hom_ext _ _)).mpr
      (areNaturallyEquivalent_refl _)⟩
  refine ⟨S, _, _, isStableDuality_whiskerLeft_comp h hf, ⟨fun i => ?_⟩⟩
  have h₂ : (nerveEquiv.symm ⟨⟨true⟩⟩ : (nerve (Codiscrete (ULift.{w + 1} Bool))) _⦋0⦌) =
      nerveEquiv.symm ⟨⟨false⟩⟩ :=
    SSet.yonedaEquiv.symm.injective ((ZeroCategory.isTerminalPoint.ofIso i).hom_ext _ _)
  exact Bool.noConfusion (congrArg (fun x => x.as.down) (nerveEquiv.symm.injective h₂))

/-- **A duality is nondegenerate**: an object of `D` that pairs to zero with every object of `C` is
zero. -/
theorem isHomInitial_of_forall {C D : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    {e : C ⊗ D ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) (d : D _⦋0⦌)
    (hd : ∀ c : C _⦋0⦌, IsHomInitial spectra.{w} (e.app _ (c, d))) : IsHomInitial D d := by
  obtain ⟨-, T, P, aD, ηD, aC, ηC, x₀, hP, haD, -, ⟨Q, hQ, hQ₁, hQ₂⟩, -⟩ := h
  obtain ⟨-, -, -, ⟨hD, hDp⟩, hDs⟩ := id haD
  let G : T ⟶ D := lift (𝟙 T) (SSet.const d) ≫ Q
  obtain ⟨z, hz⟩ := hDs.exists_zero
  have hQd : ∀ v : (D ⊗ C) _⦋0⦌, IsHomInitial D ((P ≫ G).app _ v) := by
    rintro ⟨x, c⟩
    have hcon : IsHomInitial D ((contractLeft aD e).app (op ⦋0⦌) ((x, c), d)) := by
      have := isHomInitial_app_of_preservesSmallColimits (haD.1.1 x) (hd c)
      have e' := congrArg (fun b => aD.app (op ⦋0⦌) (e.app (op ⦋0⦌) (c, d), b))
        (SSet.const_app_vertex (Z := spectra.{w}) x (e.app (op ⦋0⦌) (c, d)))
      exact e' ▸ this
    have h₁ := isHomInitial_of_areNaturallyEquivalent hQ₁.symm (x := ((x, c), d)) hcon
    have e' := congrArg (fun b => Q.app (op ⦋0⦌) (P.app (op ⦋0⦌) (x, c), b))
      (SSet.const_app_vertex (Z := T) d (P.app (op ⦋0⦌) (x, c)))
    exact e'.symm ▸ h₁
  have hzero : ∀ v, IsHomInitial D ((P ≫ SSet.const z).app _ v) := fun v => by
    rw [comp_const, SSet.const_app_vertex]; exact hz.1
  obtain ⟨H, h₀, h₁⟩ := exists_transformation_of_isHomInitial (P ≫ G) (P ≫ SSet.const z) hQd
  have heq : AreNaturallyEquivalent (P ≫ G) (P ≫ SSet.const z) :=
    ⟨H, h₀, h₁, fun v => IsStronglyInitial.isInvertibleEdge
      (isStronglyInitial_of_isHomInitial (by rw [δ_one_component, h₀]; exact hQd v))
      (isStronglyInitial_of_isHomInitial (by rw [δ_zero_component, h₁]; exact hzero v)) _⟩
  have hGz : AreNaturallyEquivalent G (SSet.const z) :=
    areNaturallyEquivalent_of_restriction hP hDp hDs (hQ.1 d)
      (preservesSmallColimits_const_of_isHomInitial hz.1) heq
  have hu : IsHomInitial D (G.app _ x₀) :=
    isHomInitial_of_areNaturallyEquivalent hGz.symm (x := x₀)
      (by rw [SSet.const_app_vertex]; exact hz.1)
  refine isHomInitial_of_areNaturallyEquivalent hQ₂ (x := d) ?_
  have e₁ := congrArg (fun b => Q.app (op ⦋0⦌) (b, d)) (SSet.const_app_vertex (Z := D) x₀ d)
  have e₂ := congrArg (fun b => Q.app (op ⦋0⦌) (x₀, b)) (SSet.const_app_vertex (Z := T) d x₀)
  exact (e₁.trans e₂.symm).symm ▸ hu

/-- In a duality with spectra the sphere pairs to a nonzero spectrum with some object. -/
theorem exists_not_isHomInitial_sphere {C : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    {e : C ⊗ spectra.{w} ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) :
    ∃ c : C _⦋0⦌, ¬ IsHomInitial spectra.{w} (e.app _ (c, S)) := by
  by_contra! hc
  have hS := isHomInitial_of_forall h S hc
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨-, -, ⟨f, hf⟩, -⟩, -⟩ := h
  have : Quasicategory spectra.{w} := InfinityFoundations.quasicategory_spectra
  exact FoundationalLemmas.SigmaInfinity.not_isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_of_isHomInitial hS) f hf

/-- **Non-example.**  A constant pairing of spectra with themselves is no duality. -/
theorem not_isStableDuality_const (S y : spectra.{w} _⦋0⦌) :
    ¬ IsStableDuality.{w} S (SSet.const y : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}) := fun h => by
  obtain ⟨c, hc⟩ := exists_not_isHomInitial_sphere h
  obtain ⟨z, hz⟩ := FoundationalLemmas.StableSpectra.isStableCategory.{w}.exists_zero
  have := isHomInitial_app_of_preservesSmallColimits (h.1.1 z) hz.1
  rw [comp_const, SSet.const_app_vertex] at this
  exact hc ((SSet.const_app_vertex (Z := spectra.{w} ⊗ spectra.{w}) y (c, S)).symm ▸ this)

/-- **Non-example.**  No pairing of spectra with the zero category is a duality, on either side. -/
theorem not_isStableDuality_zero (S : spectra.{w} _⦋0⦌) :
    (∀ e : nerve PUnit.{w + 2} ⊗ spectra.{w} ⟶ spectra.{w}, ¬ IsStableDuality.{w} S e) ∧
      ∀ e : spectra.{w} ⊗ nerve PUnit.{w + 2} ⟶ spectra.{w}, ¬ IsStableDuality.{w} S e := by
  have key : ∀ e : nerve PUnit.{w + 2} ⊗ spectra.{w} ⟶ spectra.{w}, ¬ IsStableDuality.{w} S e :=
    fun e h => by
      obtain ⟨c, hc⟩ := exists_not_isHomInitial_sphere h
      have := isHomInitial_app_of_preservesSmallColimits (h.1.1 S)
        (isZeroVertex_of_isTerminal ZeroCategory.isTerminalPoint c).1
      exact hc (congrArg (fun b => e.app (op ⦋0⦌) (c, b))
        (SSet.const_app_vertex (Z := nerve PUnit.{w + 2}) S c) ▸ this)
  exact ⟨key, fun e h => key _ (isStableDuality_braiding h)⟩

/-- The unit acts on itself from the right too. -/
theorem areNaturallyEquivalent_rightUnit {U : SSet.{u}} {S : U _⦋0⦌} [U.Quasicategory]
    (hev : IsEquivalence ((cocontinuousFunctors.{w} U U).ι ≫ SSet.evalAt U S)) {a : U ⊗ U ⟶ U}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 U) ≫ a) (𝟙 U)) :
    AreNaturallyEquivalent (lift (𝟙 U) (SSet.const S) ≫ a) (𝟙 U) := by
  have h := areNaturallyEquivalent_of_evaluation (Y := (Δ[0] : SSet.{u})) (E := U) hev
    (F := fst U Δ[0] ≫ lift (𝟙 U) (SSet.const S) ≫ a) (F' := fst U Δ[0]) ?_ ?_ ?_
  · have h' := h.comp_left (lift (𝟙 U) (stdSimplex.isTerminalObj₀.from U))
    simpa using h'
  · intro y
    simpa using ha.1 S
  · intro y
    simpa using PresentableObj.preservesSmallColimits_id U
  · have h' := hη.comp_left (SSet.const S : (Δ[0] : SSet.{u}) ⟶ U)
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h'
    rw [lift_fst_assoc, lift_fst, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    exact h'

/-- The action of a unit on itself satisfies the triangle identities. -/
theorem hasTriangleIdentities_self {U : SSet.{u}} {S : U _⦋0⦌} [U.Quasicategory]
    (hev : IsEquivalence ((cocontinuousFunctors.{w} U U).ι ≫ SSet.evalAt U S)) {a : U ⊗ U ⟶ U}
    (ha : PreservesColimitsInEachVariable.{w} a)
    (hη : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 U) ≫ a) (𝟙 U)) :
    HasTriangleIdentities.{w} a a a a S := by
  have hl : ∀ {Y : SSet.{u}} (f : Y ⟶ U),
      AreNaturallyEquivalent (lift (SSet.const S) f ≫ a) f := fun f => by
    have h := hη.comp_left f
    rwa [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h
  have hr : ∀ {Y : SSet.{u}} (f : Y ⟶ U),
      AreNaturallyEquivalent (lift f (SSet.const S) ≫ a) f := fun f => by
    have h := (areNaturallyEquivalent_rightUnit hev ha hη).comp_left f
    rwa [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h
  have hsymm : AreNaturallyEquivalent a (lift (snd U U) (fst U U) ≫ a) := by
    refine areNaturallyEquivalent_of_evaluation (E := U) hev ha.1 (fun y => ?_) ?_
    · simpa [comp_lift_assoc] using ha.2 y
    · refine (hl (𝟙 U)).trans ?_
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
      exact (hr (𝟙 U)).symm
  have hfst : ∀ {Y : SSet.{u}} {f f' : Y ⟶ U}, AreNaturallyEquivalent f f' → ∀ g : Y ⟶ U,
      AreNaturallyEquivalent (lift f g ≫ a) (lift f' g ≫ a) := fun {Y f f'} h g => by
    have e : ∀ k : Y ⟶ U, lift k g = lift g k ≫ lift (snd U U) (fst U U) := fun k => by
      rw [comp_lift, lift_snd, lift_fst]
    rw [e f, e f']
    exact ((h.lift g).comp_right _).comp_right a
  refine ⟨⟨a, ha, ?_, hη⟩, a, ha, ?_, hη⟩
  · have h := areNaturallyEquivalent_of_evaluation (E := U) hev
      (F := (α_ U U U).inv ≫ (a ▷ U) ≫ a) (F' := (α_ U U U).inv ≫ contractLeft a a) ?_ ?_ ?_
    · simpa using h.comp_left (α_ U U U).hom
    · rintro ⟨d, c⟩
      have e : lift (𝟙 U) (SSet.const ((d, c) : (U ⊗ U) _⦋0⦌)) ≫ (α_ U U U).inv ≫ (a ▷ U) ≫ a =
          (lift (𝟙 U) (SSet.const d) ≫ a) ≫ lift (𝟙 U) (SSet.const c) ≫ a := by
        rfl
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (ha.1 d) (ha.1 c)
    · rintro ⟨d, c⟩
      have e : lift (𝟙 U) (SSet.const ((d, c) : (U ⊗ U) _⦋0⦌)) ≫ (α_ U U U).inv ≫ contractLeft a a =
          lift (SSet.const ((d, c) : (U ⊗ U) _⦋0⦌) ≫ a) (𝟙 U) ≫ a := by
        rfl
      rw [e]
      exact (SSet.const_comp (X := U) ((d, c) : (U ⊗ U) _⦋0⦌) a).symm ▸ ha.2 (a.app _ (d, c))
    · have e₁ : lift (SSet.const S) (𝟙 (U ⊗ U)) ≫ (α_ U U U).inv ≫ (a ▷ U) ≫ a =
          lift (lift (SSet.const S) (fst U U) ≫ a) (snd U U) ≫ a := by
        rfl
      have e₂ : lift (SSet.const S) (𝟙 (U ⊗ U)) ≫ (α_ U U U).inv ≫ contractLeft a a =
          lift a (SSet.const S) ≫ a := by
        rfl
      rw [e₁, e₂]
      refine (hfst (hl _) _).trans ?_
      rw [lift_fst_snd, Category.id_comp]
      exact (hr a).symm
  · have h := areNaturallyEquivalent_of_evaluation (E := U) hev
      (F := (α_ U U U).inv ≫ (a ▷ U) ≫ a) (F' := (α_ U U U).inv ≫ contractRight a a) ?_ ?_ ?_
    · simpa using h.comp_left (α_ U U U).hom
    · rintro ⟨d, c⟩
      have e : lift (𝟙 U) (SSet.const ((d, c) : (U ⊗ U) _⦋0⦌)) ≫ (α_ U U U).inv ≫ (a ▷ U) ≫ a =
          (lift (𝟙 U) (SSet.const d) ≫ a) ≫ lift (𝟙 U) (SSet.const c) ≫ a := by
        rfl
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (ha.1 d) (ha.1 c)
    · rintro ⟨d, c⟩
      have e : lift (𝟙 U) (SSet.const ((d, c) : (U ⊗ U) _⦋0⦌)) ≫ (α_ U U U).inv ≫
          contractRight a a =
          (lift (SSet.const c) (𝟙 U) ≫ a) ≫ lift (𝟙 U) (SSet.const d) ≫ a := by
        rfl
      rw [e]
      exact PresentableObj.preservesSmallColimits_comp (ha.2 c) (ha.1 d)
    · have e₁ : lift (SSet.const S) (𝟙 (U ⊗ U)) ≫ (α_ U U U).inv ≫ (a ▷ U) ≫ a =
          lift (lift (SSet.const S) (fst U U) ≫ a) (snd U U) ≫ a := by
        rfl
      have e₂ : lift (SSet.const S) (𝟙 (U ⊗ U)) ≫ (α_ U U U).inv ≫ contractRight a a =
          lift (lift (snd U U) (SSet.const S) ≫ a) (fst U U) ≫ a := by
        rfl
      rw [e₁, e₂]
      refine (hfst (hl _) _).trans (AreNaturallyEquivalent.trans ?_ (hfst (hr _) _).symm)
      rw [lift_fst_snd, Category.id_comp]
      exact hsymm

/-- **Spectra are their own dual** by their action on themselves.  The hypothesis says that
colimit-preserving functors from spectra to a presentable stable infinity-category are equivalent to
their values at the sphere.  This is Gaitsgory–Rozenblyum 6.2.6, proved for every sphere spectrum of
the form `L pt` as `InfinityFoundations.isEquivalence_evalAt_spectra`. -/
theorem isStableDuality_spectra {S : spectra.{w} _⦋0⦌}
    (hS : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} E).ι ≫ evalAt E S))
    {a : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {η : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}
    (ha : IsUnitor.{w} S a η) : IsStableDuality.{w} S a := by
  obtain ⟨hq, hp⟩ := ha.2.2.2.1
  exact ⟨ha.1, _, a, a, η, a, η, S,
    isStableTensorProduct_of_unit ha.1 ⟨η, ha.2.1⟩ hp ha.2.2.2.2 hS, ha, ha,
    hasTriangleIdentities_self (hS _ hq hp ha.2.2.2.2) ha.1 ⟨η, ha.2.1⟩⟩

/-- Contraction with an object of a tensor product, carried to an equivalent tensor product. -/
theorem exists_contraction {X Y Z T T₀ : SSet.{u}} [Z.Quasicategory] {P : X ⟶ T} {P₀ : X ⟶ T₀}
    {g : T ⟶ T₀} {G : T₀ ⟶ T} (hg : SSet.PreservesSmallColimits.{w} g)
    (hgP : AreNaturallyEquivalent (P ≫ g) P₀) (hG : AreNaturallyEquivalent (G ≫ g) (𝟙 T₀))
    {t : T₀ _⦋0⦌} {Q : T₀ ⊗ Y ⟶ Z}
    (hQ : PreservesColimitsInEachVariable.{w} Q) {F F' : X ⊗ Y ⟶ Z} {k : Y ⟶ Z}
    (h : AreNaturallyEquivalent ((P₀ ▷ Y) ≫ Q) F) (hF : AreNaturallyEquivalent F F')
    (hk : AreNaturallyEquivalent (lift (SSet.const t) (𝟙 Y) ≫ Q) k) :
    ∃ Q' : T ⊗ Y ⟶ Z, PreservesColimitsInEachVariable.{w} Q' ∧
      AreNaturallyEquivalent ((P ▷ Y) ≫ Q') F' ∧
        AreNaturallyEquivalent (lift (SSet.const (G.app _ t)) (𝟙 Y) ≫ Q') k := by
  refine ⟨g ▷ Y ≫ Q, ⟨fun y => ?_, fun x => ?_⟩, ?_, ?_⟩
  · have e : lift (𝟙 T) (SSet.const y) ≫ g ▷ Y ≫ Q = g ≫ lift (𝟙 T₀) (SSet.const y) ≫ Q := by
      rfl
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp hg (hQ.1 y)
  · have e : lift (SSet.const x) (𝟙 Y) ≫ g ▷ Y ≫ Q = lift (SSet.const (g.app _ x)) (𝟙 Y) ≫ Q := by
      rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact e ▸ hQ.2 _
  · rw [← Category.assoc, ← comp_whiskerRight]
    exact (((hgP.whiskerRight Y).comp_right Q).trans h).trans hF
  · have e : lift (SSet.const (G.app _ t)) (𝟙 Y) ≫ g ▷ Y ≫ Q =
        lift (SSet.const t ≫ G ≫ g) (𝟙 Y) ≫ Q := by
      rw [lift_whiskerRight_assoc, SSet.const_comp, SSet.const_comp]
      rfl
    rw [e]
    have h₁ := hG.comp_left (SSet.const t : Y ⟶ T₀)
    rw [Category.comp_id] at h₁
    exact ((h₁.lift_left (𝟙 Y)).comp_right Q).trans hk

/-- **The choices do not matter**: a duality satisfies the triangle identities for every tensor
product of `D` and `C` and all actions of spectra.  The hypothesis is Gaitsgory–Rozenblyum 6.2.6, as
for `isStableDuality_spectra`. -/
theorem exists_hasTriangleIdentities {C D T : SSet.{w + 1}} {S : spectra.{w} _⦋0⦌}
    (hS : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} E).ι ≫ evalAt E S))
    {e : C ⊗ D ⟶ spectra.{w}} (h : IsStableDuality.{w} S e) {P : D ⊗ C ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {aD : spectra.{w} ⊗ D ⟶ D} {ηD : D ⊗ Δ[1] ⟶ D}
    (haD : IsUnitor.{w} S aD ηD) {aC : spectra.{w} ⊗ C ⟶ C} {ηC : C ⊗ Δ[1] ⟶ C}
    (haC : IsUnitor.{w} S aC ηC) : ∃ t, HasTriangleIdentities.{w} P aD aC e t := by
  obtain ⟨-, T₀, P₀, bD, θD, bC, θC, t, hP₀, hbD, hbC, ⟨Q, hQ, h₁, h₂⟩, Q', hQ', h₁', h₂'⟩ := h
  have hact : ∀ {Z : SSet.{w + 1}} {a b : spectra.{w} ⊗ Z ⟶ Z} {η θ : Z ⊗ Δ[1] ⟶ Z},
      IsUnitor.{w} S a η → IsUnitor.{w} S b θ → AreNaturallyEquivalent b a :=
    fun {Z a b η θ} ha hb => by
      obtain ⟨hq, hp⟩ := ha.2.2.2.1
      exact areNaturallyEquivalent_of_evaluation (hS Z hq hp ha.2.2.2.2) hb.1.1 ha.1.1
        (AreNaturallyEquivalent.trans ⟨θ, hb.2.1⟩ (AreNaturallyEquivalent.symm ⟨η, ha.2.1⟩))
  obtain ⟨hqD, -⟩ := haD.2.2.2.1
  obtain ⟨hqC, -⟩ := haC.2.2.2.1
  obtain ⟨g, hg, ⟨-, -, G, -, hG⟩, hgP⟩ :=
    StableTensorProductSanity.exists_isEquivalence_of_isStableTensorProduct hP hP₀
  exact ⟨_, exists_contraction hg hgP hG hQ h₁ ((hact haD hbD).comp_left _) h₂,
    exists_contraction hg hgP hG hQ' h₁' ((hact haC hbC).comp_left _) h₂'⟩

/-- **Subsets.**  Let a truth value act on subsets, and rectangles play the exterior products.  The
diagonal and the pairing "meet" satisfy the triangle identities; the empty relation, a retraction
and the pairing "both nonempty, one of them whole" do not.  None of this is a duality with values in
spectra, as subsets do not form a stable infinity-category. -/
theorem triangle_identities_of_subsets :
    HasTriangleIdentities.{0} (Relations.prodSets Bool Bool) (Relations.act Bool)
        (Relations.act Bool) (Relations.pairing fun b a => b = a)
        (nerveEquiv.symm (Set.range fun a : Bool => (a, a))) ∧
      ¬ HasTriangleIdentities.{0} (Relations.prodSets Unit Unit) (Relations.act Unit)
        (Relations.act Unit) (Relations.pairing fun _ _ => True) (nerveEquiv.symm ∅) ∧
      ¬ HasTriangleIdentities.{0} (Relations.prodSets Unit Bool) (Relations.act Unit)
        (Relations.act Bool) (Relations.pairing fun b _ => b = true)
        (nerveEquiv.symm (({()} : Set Unit) ×ˢ ({true} : Set Bool))) ∧
      ¬ HasTriangleIdentities.{0} (Relations.prodSets Bool Bool) (Relations.act Bool)
        (Relations.act Bool) (pairNerve (f := fun Y X : Set Bool =>
          (Y.Nonempty ∧ X.Nonempty) ∧ (Y = Set.univ ∨ X = Set.univ)) monotone_wholeSets)
        (nerveEquiv.symm (Set.range fun i : Bool => (i, i))) ∧
      ∀ (α : Type 1) [Nonempty α] (S : spectra.{0} _⦋0⦌)
        (e : nerve (Set α) ⊗ nerve (Set α) ⟶ spectra.{0}), ¬ IsStableDuality.{0} S e :=
  ⟨hasTriangleIdentities_equiv (Equiv.refl Bool), not_hasTriangleIdentities_empty,
    not_hasTriangleIdentities_retraction, not_hasTriangleIdentities_wholeSets,
    fun α ⟨a⟩ S e ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, h⟩, _⟩ => by
      obtain ⟨z, hz⟩ := h.exists_zero
      obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective z
      have hx := (isZeroVertex_nerve_iff_isZero x).1 hz
      exact leOfHom (hx.from_ Set.univ ≫ hx.to_ ∅) (Set.mem_univ a)⟩

end InfinityCat.StableDualitySanity
