import Canon.Bridge.Proofs.InfinityCat.FreeSections.ConeLocality
import Canon.Bridge.Proofs.InfinityCat.FreeSections.ExactSection
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.MonoidalTransports
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SectionMapEval
import Canon.Lemmas.InfinityCat.Stable.AdditiveTransport
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Descent of morphisms of sections from exact squares

Let `q` be a family of stable presentable infinity-categories, `c` a diagram in its base on a
shape `L`, `a` a map to `L` from the nerve of a category `D` and `d₀` an object going to a left
anodyne vertex.  Let a category `B` filled up by the semisimplices map to `D`, with an arrow from
`d₀` to the image of the first semisimplex.  When the maps completing squares along the faces form
a complex, exact in positive degrees and augmented by those along that arrow, restricting a
coCartesian section to `B` is bijective on the morphisms out of it.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `InfinityCat.FreeSections.bijective_map_of_exact_sectionMap`
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open CategoryTheory.Limits (pullback)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open DerivedGeometry.SupportConditions (sectionMap)

noncomputable section

namespace CategoryTheory

/-- Equal functors agree on arrows up to the identifications of the ends. -/
theorem Functor.map_eqToHom_conj_of_eq {C E : Type*} [Category C] [Category E] {F G : C ⥤ E}
    (h : F = G) {x y : C} (g : x ⟶ y) {a b : E} (p : a = F.obj x) (p' : F.obj y = b)
    (r : a = G.obj x) (r' : G.obj y = b) :
    eqToHom p ≫ F.map g ≫ eqToHom p' = eqToHom r ≫ G.map g ≫ eqToHom r' := by
  subst h
  rfl

end CategoryTheory

namespace CategoryTheory

/-- Moving the ends of an arrow there and back keeps it. -/
theorem eqToHom_conj_conj {C : Type*} [Category C] {a a' b b' : C} (h : a = a') (h' : b = b')
    (r : a' ⟶ b') :
    eqToHom h.symm ≫ (eqToHom h ≫ r ≫ eqToHom h'.symm) ≫ eqToHom h' = r := by
  subst h h'
  simp

end CategoryTheory

namespace InfinityCat.FreeSections

variable {S Z L : SSet.{u + 1}} {q : Z ⟶ S} [InnerFibration q] [Quasicategory S]
  (hq : IsCoCartesianFibration q)
  (hfib : ∀ s, ∃ _ : (fibre q s : SSet.{u + 1}).Quasicategory,
    InfinityCat.IsPresentable.{w} (fibre q s : SSet.{u + 1}))
  (hF : ∀ (s t : S _⦋0⦌) (f : Edge s t) (T : (fibre q s : SSet.{u + 1}) ⟶ fibre q t),
    IsAssociatedFunctor q f T → SSet.PreservesSmallColimits.{w} T)
  [UnivLE.{w, u + 1}] (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u + 1}))
  {B : Type (u + 1)} [Category.{0} B] {D : Type (u + 1)} [Category.{u + 1} D]
  {φ : (nerve B : SSet.{u + 1}) ⟶ nerve D} {e : B ⥤ D}
  (hφ₀ : ∀ b, φ.app (op ⦋0⦌) (nerveEquiv.symm b) = nerveEquiv.symm (e.obj b))
  (hφ₁ : ∀ {c d : B} (θ : c ⟶ d),
    φ.app (op ⦋1⦌) (nerve.edgeMk θ).edge = (nerve.edgeMk (e.map θ)).edge)
  (a : nerve D ⟶ L) (c : L ⟶ S)
  (Δ' : SemiSimplexCategory ⥤ B) [Δ'.Full] [Δ'.Faithful]
  (hΔ : ∀ b, ∃ n : ℕ, Δ'.obj ⦋n⦌ₛ = b) (hfinB : ∀ (n : ℕ) d, Finite (Δ'.obj ⦋n⦌ₛ ⟶ d))
  {d₀ : D} (l₀ : d₀ ⟶ e.obj (Δ'.obj ⦋0⦌ₛ))
  (hk : leftAnodyne (SSet.const (a.app _ (nerveEquiv.symm d₀)) : (Δ[0] : SSet.{u + 1}) ⟶ L))

/-- The section along `a` of a coCartesian section. -/
abbrev sectionAlong (s : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
    SSet.{u + 1}) _⦋0⦌) : nerve D ⟶ Z :=
  a ≫ (homVertexEquiv L Z).symm s.1.1

omit [InnerFibration q] [Quasicategory S] [UnivLE.{w, u + 1}] in
/-- It lies over the diagram. -/
theorem sectionAlong_comp (s : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
    SSet.{u + 1}) _⦋0⦌) : sectionAlong (q := q) a c s ≫ q = a ≫ c :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homVertexEquiv_symm_comp_eq q c s))

include hq hfib hF hst hφ₀ hφ₁ hΔ hfinB hk in
/-- **Exact squares make restriction bijective on morphisms out of a section.** -/
theorem bijective_map_of_exact_sectionMap
    (w' : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) ⟶
      sectionsIn (pullback.snd q (φ ≫ a ≫ c)) Set.univ)
    (hval : ∀ b, w' ≫ value (pullback.snd q (φ ≫ a ≫ c)) Set.univ b ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q (φ ≫ a ≫ c))
          (nerveEquiv.symm b)).hom ≫
          (fibre q ((φ ≫ a ≫ c).app _ (nerveEquiv.symm b))).ι =
      coCartesianSectionsEval q (fst L Δ[0] ≫ c) ((φ ≫ a).app _ (nerveEquiv.symm b)))
    (hcoc : ∀ s (f : (nerve B) _⦋1⦌), IsCoCartesianEdge (pullback.snd q (φ ≫ a ≫ c))
      (((homVertexEquiv _ (pullback q (φ ≫ a ≫ c))).symm (w'.app _ s).1).app _ f))
    (hsec : ∀ s, (homVertexEquiv _ (pullback q (φ ≫ a ≫ c))).symm (w'.app _ s).1 ≫
      pullback.fst q (φ ≫ a ≫ c) = φ ≫ sectionAlong (q := q) a c s)
    (x : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) _⦋0⦌)
    (hxc : ∀ {d d' : D} (l : d ⟶ d'),
      IsCoCartesianEdge q ((sectionAlong (q := q) a c x).app _ (nerve.edgeMk l).edge))
    (hdesc : letI : ∀ d : D, Preadditive ((truncation 2).obj (fibre q
        ((a ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
        fun _ => hoPreadditive (hst _)
      ∀ s, let τ := fun {d d' : D} (l : d ⟶ d') =>
        sectionMap (sectionAlong_comp a c x) (sectionAlong_comp a c s) hxc l
      (∀ n z, ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
          τ (e.map (Δ'.map (SemiSimplexCategory.semiFace i))) z = 0 →
          ∃ r, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            τ (e.map (Δ'.map (SemiSimplexCategory.semiFace i))) r = z) ∧
        Function.Injective (τ l₀) ∧
        ∀ z, ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
          τ (e.map (Δ'.map (SemiSimplexCategory.semiFace i))) z = 0 → ∃ g, τ l₀ g = z)
    (y : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) : SSet.{u + 1}) _⦋0⦌) :
    Function.Bijective ((mapHo w').map : (hoObj x ⟶ hoObj y) → _) := by
  let j := φ ≫ a ≫ c
  let p := pullback.snd q j
  have hp : IsCoCartesianFibration p := hq.of_isPullback (IsPullback.of_hasPullback q j)
  have := hp.1
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q
    (fst L (Δ[0] : SSet.{u + 1}) ≫ c)
  have : Quasicategory (sectionsIn p Set.univ : SSet.{u + 1}) :=
    quasicategory_fullSections_of_quasicategory
  have hfib' := exists_isPresentable_fibre_pullback hq hfib j
  have hF' := preservesSmallColimits_transport_pullback hq hfib hF j
  have hst' := isStableCategory_fibre_pullback j hst
  let : ∀ d : D, Preadditive ((truncation 2).obj (fibre q
      ((a ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => hoPreadditive (hst _)
  let : ∀ b : B, Preadditive ((truncation 2).obj (fibre p
      (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory :=
    fun b => hoPreadditive (hst' _)
  have hadd : ∀ b : B, (mapHo (levelFibreIso (q := q) (j := a ≫ c) hφ₀ b).hom).Additive :=
    fun b => by
    obtain ⟨_, hps⟩ := hfib ((a ≫ c).app _ (nerveEquiv.symm (e.obj b)))
    have := (hst' (nerveEquiv.symm b)).quasicategory
    exact additive_mapHo_of_preservesDiscrete.{w} (hst' _) (hst _)
      ((isEquivalence_of_isIso_map (levelFibreIso hφ₀ b).hom).isPresentable_iff.2 hps).1
      fun S _ => preservesColimitsOfShape_of_isIso (levelFibreIso hφ₀ b).hom
  -- the evaluations
  let ev : ∀ d : D, (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
      SSet.{u + 1}) ⟶ (fibre q ((a ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1}) :=
    fun d => Subcomplex.lift
      (coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ (nerveEquiv.symm d)))
      (range_le_fibre _ _ _ (by
        rw [coCartesianSectionsEval_comp, lift_fst_assoc, SSet.const_comp]
        rfl))
  have hevv : ∀ s d, (ev d).app _ s =
      nerveSectionVertex (sectionAlong (q := q) a c s) (sectionAlong_comp a c s) d :=
    fun s d => Subtype.ext (coCartesianSectionsEval_app_eq q c _ s)
  have hevo : ∀ s d, (mapHo (ev d)).obj (hoObj s) =
      nerveSectionObj (sectionAlong (q := q) a c s) (sectionAlong_comp a c s) d := fun s d =>
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj
      (fibre q ((a ≫ c).app _ (nerveEquiv.symm d)) : SSet.{u + 1}))) (hevv s d)
  let evMap := fun (d : D) (s : (coCartesianSections q (fst L (Δ[0] : SSet.{u + 1}) ≫ c) :
      SSet.{u + 1}) _⦋0⦌) (g : hoObj x ⟶ hoObj s) =>
    eqToHom (hevo x d).symm ≫ (mapHo (ev d)).map g ≫ eqToHom (hevo s d)
  have hevbij : ∀ s, Function.Bijective (evMap d₀ s) := fun s => by
    obtain ⟨e₀, he₀, hbij⟩ := exists_eval_bijective_map_of_leftAnodyne hq c _ hk
    obtain rfl : e₀ = ev d₀ :=
      (cancel_mono (fibre q (c.app _ (a.app _ (nerveEquiv.symm d₀)))).ι).1
        (he₀.trans (Subcomplex.lift_ι _ _).symm)
    refine ⟨fun g g' h => (hbij x s).1 ((cancel_mono (eqToHom (hevo s d₀))).1
      ((cancel_epi (eqToHom (hevo x d₀).symm)).1 h)), fun r => ?_⟩
    obtain ⟨g, hg⟩ := (hbij x s).2 (eqToHom (hevo x d₀) ≫ r ≫
      eqToHom (hevo s d₀).symm)
    exact ⟨g, (congrArg (fun t => eqToHom (hevo x d₀).symm ≫ t ≫ eqToHom (hevo s d₀)) hg).trans
      (eqToHom_conj_conj (hevo x d₀) (hevo s d₀) r)⟩
  -- the comparison of the values
  have hJ : ∀ b : B, w' ≫ value p Set.univ b ≫
      (levelFibreIso (q := q) (j := a ≫ c) hφ₀ b).hom = ev (e.obj b) := fun b => by
    refine (cancel_mono (fibre q ((a ≫ c).app _ (nerveEquiv.symm (e.obj b)))).ι).1 ?_
    refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
    refine Eq.trans ?_ (congrArg (fun z => coCartesianSectionsEval q (fst L Δ[0] ≫ c) (a.app _ z))
      (hφ₀ b))
    refine Eq.trans ?_ (hval b)
    simp only [Category.assoc]
    refine congrArg (fun f => w' ≫ value p Set.univ b ≫ f) ?_
    refine Eq.trans ?_ (fibreIsoOfIsPullback_hom_ι (IsPullback.of_hasPullback q j) _).symm
    ext d t
    rfl
  have hvc : ∀ b, SSet.PreservesSmallColimits.{w} (w' ≫ value p Set.univ b) := fun b =>
    preservesSmallColimits_value_of_eval hq j hfib hF (M := c) rfl b
      ((φ ≫ a).app _ (nerveEquiv.symm b)) rfl (hval b)
  have hcoc' : ∀ s {d d' : B} (θ : d ⟶ d'), IsCoCartesianEdge p
      (((homVertexEquiv _ (pullback q j)).symm (w'.app _ s).1).app _ (nerve.edgeMk θ).edge) :=
    fun s _ _ θ => hcoc s (nerve.edgeMk θ).edge
  choose Φ hΦJ hΦ using fun s => exists_addEquiv_transportMap (e := e) hφ₀ hadd hφ₁
    (sectionAlong_comp a c x) (sectionAlong_comp a c s) hxc (hsec x) (hsec s)
    (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hcoc' x) θ)
  have hΦv : ∀ s (g : hoObj x ⟶ hoObj s),
      Φ s (Δ'.obj ⦋0⦌ₛ) ((mapHo (value p Set.univ (Δ'.obj ⦋0⦌ₛ))).map ((mapHo w').map g)) =
        sectionMap (sectionAlong_comp a c x) (sectionAlong_comp a c s) hxc l₀
          (evMap d₀ s g) := fun s g => by
    refine (hΦJ s (Δ'.obj ⦋0⦌ₛ) _).trans ?_
    refine Eq.trans ?_ (DerivedGeometry.SupportConditions.sectionMap_map_eval a c l₀ (ev _)
      (Subcomplex.lift_ι _ _) (ev _) (Subcomplex.lift_ι _ _) rfl rfl (sectionAlong_comp a c x)
      (sectionAlong_comp a c s) hxc (hevv x _) (hevv s _) (hevv x _) (hevv s _) g).symm
    exact Functor.map_eqToHom_conj_of_eq (F := mapHo w' ⋙ mapHo (value p Set.univ _) ⋙
      mapHo (levelFibreIso (q := q) (j := a ≫ c) hφ₀ _).hom)
      ((congrArg (mapHo w' ⋙ ·) (mapHo_comp _ _).symm).trans
        ((mapHo_comp _ _).symm.trans (congrArg mapHo (hJ _)))) g _ _ _ _
  have hsum : ∀ s (n : ℕ) r, Φ s (Δ'.obj ⦋n + 1⦌ₛ) (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
        (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hcoc' x) θ)
        (Δ'.map (SemiSimplexCategory.semiFace i)) (HomotopyCategory.mk (w'.app _ s)) r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • sectionMap (sectionAlong_comp a c x)
        (sectionAlong_comp a c s) hxc (e.map (Δ'.map (SemiSimplexCategory.semiFace i)))
        (Φ s (Δ'.obj ⦋n⦌ₛ) r) := fun s n r =>
    (map_sum (Φ s (Δ'.obj ⦋n + 1⦌ₛ)) _ _).trans (Finset.sum_congr rfl fun i _ =>
      (map_zsmul (Φ s (Δ'.obj ⦋n + 1⦌ₛ)) _ _).trans (congrArg (_ • ·) (hΦ s _ r)))
  refine bijective_map_of_exact_transport hp hfib' hF' w' hvc hst' Δ' hΔ hfinB
    (isStableCategory_coCartesianSections_of_isPresentable hq hfib hF hst rfl)
    (hasColimitsOfShape_coCartesianSections_of_isPresentable hq hfib hF rfl fun n => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
      exact Countable.toSmall _)
    (hcoc' x) (fun s n r hr => ?_) (fun s g g' h => ?_) (fun s r hr => ?_) y
  · obtain ⟨b, hb⟩ := (hdesc s).1 n (Φ s _ r)
      ((hsum s (n + 1) r).symm.trans ((congrArg _ hr).trans (map_zero _)))
    refine ⟨(Φ s _).symm b, (Φ s _).injective ((hsum s n _).trans ?_)⟩
    rw [AddEquiv.apply_symm_apply]
    exact hb
  · exact (hevbij s).1 ((hdesc s).2.1
      ((hΦv s g).symm.trans ((congrArg _ h).trans (hΦv s g'))))
  · obtain ⟨g₀, hg₀⟩ := (hdesc s).2.2 (Φ s _ r)
      ((hsum s 0 r).symm.trans ((congrArg _ hr).trans (map_zero _)))
    obtain ⟨g, rfl⟩ := (hevbij s).2 g₀
    exact ⟨g, (Φ s _).injective ((hΦv s g).trans hg₀)⟩

end InfinityCat.FreeSections

end
