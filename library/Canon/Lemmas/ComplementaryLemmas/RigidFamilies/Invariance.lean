import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.CartesianCriterion
import Canon.Lemmas.FurtherTheory.ModuleAlong.LeftActionColimits
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration

/-!
# Adjointable families along equivalences over the base

Right adjoints of transports, their continuity and right adjointable squares pass along
equivalences of coCartesian fibrations over the nerve of a category.

## Main results

* `ComplementaryLemmas.exists_rightAdjoint_of_isEquivalenceOver`: right adjoints of transports, and
  whether they preserve small colimits.
* `ComplementaryLemmas.isRightAdjointableAlong_of_isEquivalenceOver`: right adjointable squares.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

section Cartesian

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃}
  [Category.{v₃} 𝒴] {E : 𝒳 ⥤ 𝒴} {π : 𝒴 ⥤ 𝒮} [E.Full] [E.Faithful] {R S R' S' : 𝒮} {f : R ⟶ S}
  {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'}

omit [E.Full] [E.Faithful] in
/-- A morphism lies over another one when its image does. -/
theorem isHomLift_of_map {a b : 𝒳} {φ : a ⟶ b} (h : π.IsHomLift f (E.map φ)) :
    (E ⋙ π).IsHomLift f φ := by
  have := h
  exact IsHomLift.of_fac (E ⋙ π) f φ (IsHomLift.domain_eq π f (E.map φ))
    (IsHomLift.codomain_eq π f (E.map φ)) (IsHomLift.fac π f (E.map φ))

/-- A fully faithful functor over the base that reaches every object over the source of `f`
preserves cartesian morphisms over `f`. -/
theorem isCartesian_map
    (hR : ∀ a', π.obj a' = R → ∃ (a : 𝒳) (i : E.obj a ≅ a'), π.IsHomLift (𝟙 R) i.hom)
    {a b : 𝒳} {φ : a ⟶ b} (h : (E ⋙ π).IsCartesian f φ) : π.IsCartesian f (E.map φ) := by
  have := isHomLift_map_of_comp E π f φ
  refine { universal_property := fun {a'} κ hκ => ?_ }
  obtain ⟨x, i, hi⟩ := hR a' (IsHomLift.domain_eq π f κ)
  obtain ⟨κ', hκ'⟩ := E.map_surjective (i.hom ≫ κ)
  have : (E ⋙ π).IsHomLift f κ' := isHomLift_of_map (hκ' ▸ inferInstance)
  let χ := Functor.IsCartesian.map (E ⋙ π) f φ κ'
  have hχ : χ ≫ φ = κ' := Functor.IsCartesian.fac (E ⋙ π) f φ κ'
  have : π.IsHomLift (𝟙 R) (E.map χ) := isHomLift_map_of_comp E π (𝟙 R) χ
  refine ⟨i.inv ≫ E.map χ, ⟨inferInstance, ?_⟩, fun n ⟨hn, hn'⟩ => ?_⟩
  · rw [Category.assoc, ← E.map_comp, hχ, hκ', i.inv_hom_id_assoc]
  · obtain ⟨m, hm⟩ := E.map_surjective (i.hom ≫ n)
    have : (E ⋙ π).IsHomLift (𝟙 R) m := isHomLift_of_map (hm ▸ inferInstance)
    have h₁ : m = χ := Functor.IsCartesian.map_uniq (E ⋙ π) f φ κ' m (E.map_injective (by
      rw [E.map_comp, hm, hκ', Category.assoc, hn']))
    rw [← h₁, hm, i.inv_hom_id_assoc]

/-- An equivalence over the base that preserves cocartesian morphisms carries squares that preserve
cartesian morphisms to such squares. -/
theorem preservesCartesianAlong_of_equivalence
    (hE : ∀ (T : 𝒮) a', π.obj a' = T → ∃ (a : 𝒳) (i : E.obj a ≅ a'), π.IsHomLift (𝟙 T) i.hom)
    (hc : ∀ {T T' : 𝒮} (g : T ⟶ T') {a b : 𝒳} (φ : a ⟶ b), (E ⋙ π).IsStronglyCocartesian g φ →
      π.IsStronglyCocartesian g (E.map φ))
    (hl : (E ⋙ π).HasCocartesianLifts) (hf : (E ⋙ π).HasCartesianAlong f)
    (w : f ≫ v = u ≫ f') (h : (E ⋙ π).PreservesCartesianAlong f u v f') :
    π.PreservesCartesianAlong f u v f' := by
  refine .of_exists fun c' hc' => ?_
  obtain ⟨c, i, hi⟩ := hE S c' hc'
  obtain ⟨a, φ, hφ⟩ := hf c (IsHomLift.domain_eq π (𝟙 S) i.hom)
  obtain ⟨a₁, χa, hχa⟩ := hl.exists_lift u (IsHomLift.domain_eq (E ⋙ π) f φ)
  obtain ⟨c₁, χc, hχc⟩ := hl.exists_lift v (IsHomLift.codomain_eq (E ⋙ π) f φ)
  have : (E ⋙ π).IsHomLift (u ≫ f') (φ ≫ χc) :=
    w ▸ (inferInstance : (E ⋙ π).IsHomLift (f ≫ v) (φ ≫ χc))
  let φ₁ : a₁ ⟶ c₁ := Functor.IsStronglyCocartesian.map (E ⋙ π) u χa (g := f') rfl (φ ≫ χc)
  have hφ₁ : χa ≫ φ₁ = φ ≫ χc := Functor.IsStronglyCocartesian.fac (E ⋙ π) u χa rfl _
  have h₁ := h φ hφ χa χc φ₁ hχa hχc inferInstance hφ₁
  have := isCartesian_map (hE R) hφ
  have := hc v χc hχc
  have h₂ : π.IsStronglyCocartesian (𝟙 S ≫ v) (i.inv ≫ E.map χc) := inferInstance
  rw [Category.id_comp] at h₂
  refine ⟨_, _, _, E.map φ ≫ i.hom, E.map χa, i.inv ≫ E.map χc, E.map φ₁, inferInstance,
    hc u χa hχa, h₂, ?_, isCartesian_map (hE R') h₁⟩
  rw [← E.map_comp, hφ₁, E.map_comp, Category.assoc, i.hom_inv_id_assoc]

end Cartesian

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{0} P] {X Y : SSet.{u}} {p : X ⟶ nerve P} {q : Y ⟶ nerve P}
  {e : X ⟶ Y} {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- Squares that preserve cartesian arrows do so in equivalent families. -/
theorem preservesCartesianAlong_of_isEquivalenceOver (hp : IsCoCartesianFibration p)
    (he : IsEquivalenceOver p q e) (w : top ≫ right = left ≫ bottom)
    (hf : (indexFunctor p).HasCartesianAlong top)
    (h : (indexFunctor p).PreservesCartesianAlong top left right bottom) :
    (indexFunctor q).PreservesCartesianAlong top left right bottom := by
  have hq := he.isCoCartesianFibration hp
  have := hp.1
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have hE : (mapHomotopyCategory ((truncation 2).map e)).IsEquivalence :=
    isEquivalence_hoFunctor_map he.isEquivalence
  have hi (T : P) := isEquivalence_hoFunctor_map (he.isEquivalence_fibreMap (nerveEquiv.symm T))
  have he' := he.isEquivalence
  obtain rfl := he.1
  have hl := hasCocartesianLifts_indexFunctor _ hp
  have hs {T T' : P} (g : T ⟶ T') {a b} (φ : a ⟶ b) := isStronglyCocartesian_map hp e rfl
    (fun _ => (FoundationalLemmas.isCoCartesianEdge_app_iff he' _).2) g φ
  rw [← mapHomotopyCategory_comp_indexFunctor] at hf h hl hs
  refine preservesCartesianAlong_of_equivalence (fun T a' ha => ?_) hs hl hf w h
  obtain ⟨y, rfl⟩ := exists_fibre_vertex_mk a' ha
  let t : (nerve P) _⦋0⦌ := nerveEquiv.symm T
  let F := (hoFunctor.map (fibreMap e he.1 t)).toFunctor
  have := hi T
  let y' : hoFunctor.obj (fibreQCat q T).obj := HomotopyCategory.mk y
  obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective (F.objPreimage y')
  let m : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat q T).obj)
      ((fibreMap e he.1 t).app _ x) ≅ HomotopyCategory.mk y :=
    eqToIso (congrArg F.obj hx) ≪≫ F.objObjPreimageIso y'
  exact ⟨HomotopyCategory.mk x.1, (fibreHo q T).mapIso m, isHomLift_fibreHo_map m.hom⟩

variable [InnerFibration p] [InnerFibration q] {a b : P} {f : a ⟶ b}

/-- **Right adjoints of transports** pass along equivalences over the base, and so does their
preservation of small colimits. -/
theorem exists_rightAdjoint_of_isEquivalenceOver (hp : IsCoCartesianFibration p)
    (he : IsEquivalenceOver p q e) {t : Transport q f} {R : fibreQCat q b ⟶ fibreQCat q a}
    (adj : Bicategory.Adjunction t.functor R) (s : Transport p f) :
    ∃ R' : fibreQCat p b ⟶ fibreQCat p a, Nonempty (Bicategory.Adjunction s.functor R') ∧
      (PreservesSmallColimits.{w} R.hom → PreservesSmallColimits.{w} R'.hom) := by
  have hq := he.isCoCartesianFibration hp
  have hi (c : P) := he.isEquivalence_fibreMap (nerveEquiv.symm c)
  have hc : ∀ z : X _⦋1⦌, IsCoCartesianEdge p z → IsCoCartesianEdge q (e.app _ z) := by
    have := quasicategory_of_innerFibration p
    have := quasicategory_of_innerFibration q
    have he' := he.isEquivalence
    obtain rfl := he.1
    exact fun z => (FoundationalLemmas.isCoCartesianEdge_app_iff he' _).2
  let Φ (c : P) : fibreQCat p c ⟶ fibreQCat q c :=
    ObjectProperty.homMk (fibreMap e he.1 (nerveEquiv.symm c))
  have hst : AreNaturallyEquivalent (s.functor.hom ≫ (Φ b).hom) ((Φ a).hom ≫ t.functor.hom) :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hq e he.1 hc (f := nerve.edgeMk f)
      ⟨s.homotopy, s.isCoCartesian, s.ι₀_homotopy, s.ι₁_homotopy⟩
      ⟨t.homotopy, t.isCoCartesian, t.ι₀_homotopy, t.ι₁_homotopy⟩
  obtain ⟨adj'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩
  obtain ⟨R', hR', h⟩ := exists_rightAdjoint_square s.functor adj' (hi a) (hi b) hst
  refine ⟨R', (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 hR', fun hR => ?_⟩
  have (c : P) := quasicategory_fibre p (nerveEquiv.symm c)
  have (c : P) := quasicategory_fibre q (nerveEquiv.symm c)
  have : Quasicategory (fibreQCat q a).obj := (fibreQCat q a).property
  exact FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp (hi a)
    ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).2
      (PresentableObj.preservesSmallColimits_comp (hi b).preservesSmallColimits hR))

/-- **Right adjointable squares** pass along equivalences over the base. -/
theorem isRightAdjointableAlong_of_isEquivalenceOver (hp : IsCoCartesianFibration p)
    (he : IsEquivalenceOver p q e) (w : top ≫ right = left ≫ bottom)
    (h : IsRightAdjointableAlong q top left right bottom) :
    IsRightAdjointableAlong p top left right bottom := by
  have hq := he.isCoCartesianFibration hp
  obtain ⟨g, hg, -⟩ := he.exists_inverse hp
  have hc := preservesCartesianAlong_of_isEquivalenceOver hq hg w h.hasCartesianAlong
    h.preservesCartesianAlong
  obtain ⟨G, -, -, G', -, -, R, R', adj, adj', -⟩ := h
  obtain ⟨s⟩ := Transport.exists_transport hp top
  obtain ⟨s'⟩ := Transport.exists_transport hp bottom
  obtain ⟨_, ⟨a⟩, -⟩ := exists_rightAdjoint_of_isEquivalenceOver.{u} hp he adj s
  obtain ⟨_, ⟨a'⟩, -⟩ := exists_rightAdjoint_of_isEquivalenceOver.{u} hp he adj' s'
  exact isRightAdjointableAlong_of_preservesCartesianAlong hp w a a' hc

end ComplementaryLemmas
