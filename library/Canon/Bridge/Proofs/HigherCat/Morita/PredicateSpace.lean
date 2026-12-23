import Canon.HigherCat.AlgUple
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointwiseCore
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.TrivialCores
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Uple spaces of algebras with a property

For a map `p : C ⟶ N((Δⁿ)ᵒᵖ)` and a property of maps over the base from the nerves of the
opposites of the categories `Δⁿ_{/I}` to `C` which is stable under restriction, the chains of maps
of such algebras form an uple simplicial space. For the property of being composite this is the
uple space of composite algebras, and any other one is isomorphic to it. A trivial fibration over
the base which matches two properties induces a levelwise trivial fibration of uple spaces.

## Main results

* `InfinityCat.core_eq_core`: in a quasicategory the cores of the two parts of the library agree.
* `InfinityCat.rlp_coreMap`: a trivial fibration of quasicategories gives one of cores.
* `HigherCat.Bridge.predUple`: the uple space of algebras with a property.
* `HigherCat.Bridge.isAlgUple_predUple`, `HigherCat.Bridge.nonempty_iso_predUple`
* `HigherCat.Bridge.rlp_predUpleMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- In a quasicategory the invertible edges are the equivalences. -/
theorem isInvertibleEdge_iff_isEquivalenceEdge [Quasicategory X] {x y : X _⦋0⦌} (f : Edge x y) :
    IsInvertibleEdge f ↔ IsEquivalenceEdge_o f := by
  refine ⟨?_, fun ⟨I⟩ => ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩⟩
  rintro ⟨g, l, ⟨c⟩, ⟨d⟩⟩
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  have hc := c.toTruncated.homotopyCategory₂_fac
  have hd := d.toTruncated.homotopyCategory₂_fac
  refine ⟨⟨Truncated.HomotopyCategory₂.homMk g.toTruncated, hc, ?_⟩⟩
  calc _ = (Truncated.HomotopyCategory₂.homMk l.toTruncated ≫
        Truncated.HomotopyCategory₂.homMk f.toTruncated) ≫
        Truncated.HomotopyCategory₂.homMk g.toTruncated ≫
        Truncated.HomotopyCategory₂.homMk f.toTruncated := by
          rw [hd]; exact (Category.id_comp _).symm
    _ = _ := by
      rw [Category.assoc, ← Category.assoc (Truncated.HomotopyCategory₂.homMk f.toTruncated)]
      erw [hc, Category.id_comp]
      exact hd

/-- In a quasicategory the cores of the two parts of the library agree. -/
theorem core_eq_core (X : SSet.{u}) [Quasicategory X] : core X = SSet.core X :=
  Subfunctor.ext (funext fun _ => Set.ext fun _ => forall_congr' fun _ =>
    isInvertibleEdge_iff_isEquivalenceEdge _)

/-- The core of a quasicategory is a Kan complex. -/
theorem kanComplex_core (X : SSet.{u}) [Quasicategory X] : KanComplex (core X : SSet.{u}) :=
  core_eq_core X ▸ SSet.kanComplex_core_of_quasicategory X

/-- A trivial fibration onto a quasicategory restricts to a trivial fibration of cores. -/
theorem rlp_coreMap [Quasicategory Y] (φ : X ⟶ Y)
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coreMap φ) := by
  have := SSet.quasicategory_of_rlp hφ
  have e : coreMap φ = Subcomplex.homOfLE (core_eq_core X).le ≫ SSet.coreMap φ ≫
      Subcomplex.homOfLE (core_eq_core Y).ge :=
    (cancel_mono (core Y).ι).1 rfl
  have : IsIso (Subcomplex.homOfLE (core_eq_core X).le) :=
    ⟨Subcomplex.homOfLE (core_eq_core X).ge, rfl, rfl⟩
  have : IsIso (Subcomplex.homOfLE (core_eq_core Y).ge) :=
    ⟨Subcomplex.homOfLE (core_eq_core Y).le, rfl, rfl⟩
  rw [e]
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso _ _ _).2
      (SSet.rlp_coreMap SSet.hasEquivalenceHornFillers φ hφ))

end InfinityCat

namespace HigherCat.Bridge

open InfinityCat

variable {n : ℕ} {C E : SSet.{u}} (p : C ⟶ NDelta.{u} n)
  (P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop)

/-- The maps over the base from the nerve of the opposite of `Δⁿ_{/I}` whose vertices have the
property `P`. -/
noncomputable def predAlg (I : Fin n → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj C).Subcomplex :=
  fibre ((ihom (NDelta.over.{u} I)).map p) (homVertexEquiv _ _ (NDelta.overProj.{u} I)) ⊓
    fullSubcomplex ((ihom (NDelta.over.{u} I)).obj C) {x | P I ((homVertexEquiv _ C).symm x)}

/-- A property of maps over the base is stable if restriction along maps of shapes keeps it. -/
def PredStable : Prop :=
  ∀ ⦃I J : Fin n → SimplexCategory⦄ (f : I ⟶ J) (M : NDelta.over.{u} J ⟶ C),
    M ≫ p = NDelta.overProj.{u} J → P J M → P I ((NDelta.overFunctor.{u} n).map f ≫ M)

variable {p P}

/-- The maps over the base are the simplices of the fibre all of whose vertices are. -/
theorem predAlg_le_over (I : Fin n → SimplexCategory) :
    predAlg p P I ≤ predAlg p (fun I M => M ≫ p = NDelta.overProj.{u} I ∧ P I M) I := by
  intro Δ s hs
  refine ⟨hs.1, fun v => ⟨?_, hs.2 v⟩⟩
  have hv : ((ihom (NDelta.over.{u} I)).obj C).map v.op s ∈
      (fibre ((ihom (NDelta.over.{u} I)).map p)
        (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj (op ⦋0⦌) :=
    Subfunctor.map _ v.op hs.1
  rw [vertex_mem_fibre_iff] at hv
  obtain ⟨M, hM⟩ := (homVertexEquiv _ C).surjective
    (((ihom (NDelta.over.{u} I)).obj C).map v.op s)
  show (homVertexEquiv _ C).symm _ ≫ p = _
  rw [← hM] at hv ⊢
  rw [Equiv.symm_apply_apply]
  exact (homVertexEquiv _ _).injective hv

theorem range_restrAlg_le (h : PredStable p P) {I J : Fin n → SimplexCategory} (f : I ⟶ J) :
    Subcomplex.range ((predAlg p P J).ι ≫
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app C) ≤ predAlg p P I :=
  (Subcomplex.image_eq_range (predAlg p P J)
      ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app C)).symm.le.trans
    ((Subcomplex.image_monotone _ (predAlg_le_over (p := p) (P := P) J)).trans
      (image_fibre_inf_fullSubcomplex_pre_le ((NDelta.overFunctor.{u} n).map f) p
        (NDelta.overProj.{u} J) (P := fun M => M ≫ p = NDelta.overProj.{u} J ∧ P J M) (Q := P I)
        fun M hM => h f M hM.1 hM.2))

/-- Restriction of algebras with a stable property along a map of shapes. -/
noncomputable def restrAlg (h : PredStable p P) {I J : Fin n → SimplexCategory} (f : I ⟶ J) :
    (predAlg p P J : SSet.{u}) ⟶ (predAlg p P I : SSet.{u}) :=
  Subcomplex.lift _ (range_restrAlg_le h f)

variable (p P)

/-- The inclusion of the chains of algebras with a property into all chains. -/
noncomputable def predIncl (K : Fin (n + 1) → SimplexCategory) :
    (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
      (predAlg p P ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}) ⟶
      ((algAmbient n).obj C).obj (op K) :=
  (core _).ι ≫ (ihom (stdSimplex.{u}.obj (K (Fin.last n)))).map
    (predAlg p P ((initFunctor n).obj K)).ι

instance mono_predIncl (K : Fin (n + 1) → SimplexCategory) : Mono (predIncl p P K) :=
  @mono_comp _ _ _ _ _ _ _ _
    (Functor.map_mono (ihom (stdSimplex.{u}.obj (K (Fin.last n))))
      (predAlg p P ((initFunctor n).obj K)).ι)

variable {p P}

/-- The transition maps between chains of algebras with a stable property. -/
noncomputable def predMap (h : PredStable p P) {K K' : Fin (n + 1) → SimplexCategory}
    (f : K ⟶ K') :
    (core ((ihom (stdSimplex.{u}.obj (K' (Fin.last n)))).obj
      (predAlg p P ((initFunctor n).obj K') : SSet.{u})) : SSet.{u}) ⟶
      (core ((ihom (stdSimplex.{u}.obj (K (Fin.last n)))).obj
        (predAlg p P ((initFunctor n).obj K) : SSet.{u})) : SSet.{u}) :=
  coreMap ((ihom _).map (restrAlg h ((initFunctor n).map f)) ≫
    (MonoidalClosed.pre (stdSimplex.{u}.map (f (Fin.last n)))).app _)

theorem predMap_predIncl (h : PredStable p P) {K K' : Fin (n + 1) → SimplexCategory}
    (f : K ⟶ K') :
    predMap h f ≫ predIncl p P K = predIncl p P K' ≫ ((algAmbient n).obj C).map f.op := by
  show coreMap _ ≫ (core _).ι ≫ (ihom _).map _ = _
  rw [coreMap_ι_assoc, Category.assoc]
  have e₁ := (MonoidalClosed.pre (stdSimplex.{u}.map (f (Fin.last n)))).naturality
    (predAlg p P ((initFunctor n).obj K)).ι
  have e₂ : restrAlg h ((initFunctor n).map f) ≫ (predAlg p P ((initFunctor n).obj K)).ι =
      (predAlg p P ((initFunctor n).obj K')).ι ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app C :=
    Subcomplex.lift_ι _ _
  have e₃ := congrArg (ihom (stdSimplex.{u}.obj (K' (Fin.last n)))).map e₂
  refine (congrArg ((core _).ι ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  refine ((congrArg ((ihom _).map _ ≫ ·) e₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (((Functor.map_comp _ _ _).symm.trans e₃).trans
    (Functor.map_comp _ _ _))).trans ?_
  exact Category.assoc _ _ _

/-- The uple space of chains of algebras with a stable property. -/
noncomputable def predUple (h : PredStable p P) : NUpleSimplicialSpace.{u} (n + 1) where
  obj K := (core ((ihom (stdSimplex.{u}.obj (K.unop (Fin.last n)))).obj
    (predAlg p P ((initFunctor n).obj K.unop) : SSet.{u})) : SSet.{u})
  map f := predMap h f.unop
  map_id K := (cancel_mono (predIncl p P K.unop)).1 <| by
    rw [predMap_predIncl, Category.id_comp]
    show _ ≫ ((algAmbient n).obj C).map (𝟙 K) = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp {K K' K''} f g := (cancel_mono (predIncl p P K''.unop)).1 <| by
    rw [predMap_predIncl, Category.assoc, predMap_predIncl, ← Category.assoc, predMap_predIncl,
      Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl

/-- The embedding of the chains of algebras with a stable property into all chains. -/
noncomputable def predUpleIncl (h : PredStable p P) : predUple h ⟶ (algAmbient n).obj C where
  app K := predIncl p P K.unop
  naturality _ _ f := predMap_predIncl h f.unop

variable (p) in
/-- The simplices over the base with composite vertices are the composite algebras. -/
theorem predAlg_isComposite (I : Fin n → SimplexCategory) :
    predAlg p (DeltaAlg.IsComposite p) I = compositeAlg p I :=
  le_antisymm (fun _ _ hs => ⟨⟨hs.1, fun v => (hs.2 v).2.2.1⟩, hs.2⟩)
    fun _ _ hs => ⟨hs.1.1, hs.2⟩

theorem range_predIncl_eq (K : Fin (n + 1) → SimplexCategory) :
    Subcomplex.range (predIncl p (DeltaAlg.IsComposite p) K) =
      algLevel p ((initFunctor n).obj K) (K (Fin.last n)) := by
  rw [predIncl, predAlg_isComposite]
  rfl

/-- The uple space of algebras which are composite is the uple space of composite algebras. -/
theorem isAlgUple_predUple (h : PredStable p (DeltaAlg.IsComposite p)) :
    IsAlgUple p (predUple h) :=
  ⟨predUpleIncl h, fun K => ⟨inferInstanceAs (Mono (predIncl p _ K)), range_predIncl_eq K⟩⟩

/-- Two levelwise injective maps of uple spaces with the same images have sources which are
isomorphic compatibly with the maps. -/
theorem exists_iso_comp_eq_of_range_eq {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Z) (g : Y ⟶ Z)
    [∀ K, Mono (f.app K)] [∀ K, Mono (g.app K)]
    (h : ∀ K, Subcomplex.range (f.app K) = Subcomplex.range (g.app K)) :
    ∃ e : X ≅ Y, e.hom ≫ g = f := by
  let e : ∀ K, X.obj K ≅ Y.obj K := fun K =>
    asIso (Subcomplex.toRange (f.app K)) ≪≫ eqToIso (congrArg (fun S => (Subfunctor.toFunctor S))
      (h K)) ≪≫ (asIso (Subcomplex.toRange (g.app K))).symm
  have he : ∀ K, (e K).hom ≫ g.app K = f.app K := fun K => by
    have key : ∀ (S T : (Z.obj K).Subcomplex) (hST : S = T),
        (eqToIso (congrArg (fun S => Subfunctor.toFunctor S) hST)).hom ≫ T.ι = S.ι := by
      rintro S _ rfl; rfl
    have hg : (asIso (Subcomplex.toRange (g.app K))).inv ≫ g.app K =
        (Subcomplex.range (g.app K)).ι := by
      rw [Iso.inv_comp_eq]; rfl
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hg, key _ _ (h K)]
    rfl
  refine ⟨NatIso.ofComponents e fun {K K'} φ => (cancel_mono (g.app K')).1 ?_,
    NatTrans.ext (funext he)⟩
  rw [Category.assoc, he, Category.assoc, g.naturality, f.naturality, ← Category.assoc, he]

/-- Two levelwise injective maps of uple spaces with the same images have isomorphic sources. -/
theorem nonempty_iso_of_range_eq {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Z) (g : Y ⟶ Z)
    [∀ K, Mono (f.app K)] [∀ K, Mono (g.app K)]
    (h : ∀ K, Subcomplex.range (f.app K) = Subcomplex.range (g.app K)) : Nonempty (X ≅ Y) :=
  (exists_iso_comp_eq_of_range_eq f g h).elim fun e _ => ⟨e⟩

/-- Any uple space of composite algebras is isomorphic to that of algebras which are
composite. -/
theorem nonempty_iso_predUple (h : PredStable p (DeltaAlg.IsComposite p))
    {Y : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgUple p Y) : Nonempty (Y ≅ predUple h) := by
  obtain ⟨ι, hι⟩ := hY
  have : ∀ K, Mono (ι.app K) := fun K => (hι K.unop).1
  have : ∀ K, Mono ((predUpleIncl h).app K) := fun K =>
    inferInstanceAs (Mono (predIncl p _ K.unop))
  exact nonempty_iso_of_range_eq ι (predUpleIncl h) fun K =>
    (hι K.unop).2.trans (range_predIncl_eq K.unop).symm

/-- Over an inner fibration the levels of chains of algebras with a property are Kan complexes. -/
theorem kanComplex_predUple_obj [InnerFibration p] (h : PredStable p P)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : KanComplex ((predUple h).obj K) := by
  have : Quasicategory (predAlg p P ((initFunctor n).obj K.unop) : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  exact kanComplex_core _

/-! ### Maps over the base -/

variable {q : E ⟶ NDelta.{u} n} {Q : ∀ I : Fin n → SimplexCategory,
  (NDelta.over.{u} I ⟶ E) → Prop} (φ : E ⟶ C)

/-- Composition with a map over the base respects the properties. -/
theorem range_mapAlg_le (hφ : φ ≫ p = q)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ φ)) (I : Fin n → SimplexCategory) :
    Subcomplex.range ((predAlg q Q I).ι ≫ (ihom (NDelta.over.{u} I)).map φ) ≤ predAlg p P I := by
  rintro Δ _ ⟨⟨s, hs⟩, rfl⟩
  refine ⟨?_, fun v => ?_⟩
  · show (((ihom (NDelta.over.{u} I)).map φ ≫ (ihom (NDelta.over.{u} I)).map p).app Δ s) ∈
      (Subcomplex.ofSimplex _).obj Δ
    rw [← CategoryTheory.Functor.map_comp, hφ]
    exact hs.1
  · have hv := (predAlg_le_over I _ hs).2 v
    show P I ((homVertexEquiv _ C).symm (((ihom (NDelta.over.{u} I)).obj C).map v.op
      (((ihom (NDelta.over.{u} I)).map φ).app Δ s)))
    rw [← NatTrans.naturality_apply]
    have key : ∀ x : ((ihom (NDelta.over.{u} I)).obj E) _⦋0⦌,
        (homVertexEquiv _ C).symm (((ihom (NDelta.over.{u} I)).map φ).app _ x) =
          (homVertexEquiv _ E).symm x ≫ φ := fun x => by
      obtain ⟨M, rfl⟩ := (homVertexEquiv _ E).surjective x
      rw [Equiv.symm_apply_apply]
      exact (homVertexEquiv _ C).symm_apply_eq.2 rfl
    rw [key]
    exact hQP I _ hv.1 hv.2

/-- The map of uple spaces of algebras given by a map over the base. -/
noncomputable def predUpleMap (hQ : PredStable q Q) (hP : PredStable p P) (hφ : φ ≫ p = q)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ φ)) : predUple hQ ⟶ predUple hP where
  app K := coreMap ((ihom _).map (Subcomplex.lift _ (range_mapAlg_le φ hφ hQP _)))
  naturality {K K'} f := (cancel_mono (predIncl p P K'.unop)).1 <| by
    have key : ∀ L : (Fin (n + 1) → SimplexCategory),
        coreMap ((ihom _).map (Subcomplex.lift _
          (range_mapAlg_le (Q := Q) (P := P) φ hφ hQP _))) ≫ predIncl p P L =
          predIncl q Q L ≫ ((algAmbient n).map φ).app (op L) := fun L => by
      show coreMap _ ≫ (core _).ι ≫ _ = ((core _).ι ≫ _) ≫ _
      refine (coreMap_ι_assoc _ _).trans ((congrArg ((core _).ι ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)
      exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Subcomplex.lift_ι _ _))).trans
        (Functor.map_comp _ _ _)
    show (predMap hQ f.unop ≫ _) ≫ _ = (_ ≫ predMap hP f.unop) ≫ _
    rw [Category.assoc, key, Category.assoc, predMap_predIncl, ← Category.assoc,
      predMap_predIncl, ← Category.assoc _ (predIncl p P K.unop), key, Category.assoc,
      Category.assoc]
    exact congrArg (predIncl q Q K.unop ≫ ·) (((algAmbient n).map φ).naturality f)

/-- A trivial fibration over the base matching two properties gives a levelwise trivial
fibration of uple spaces. -/
theorem rlp_predUpleMap [InnerFibration p] (hQ : PredStable q Q) (hP : PredStable p P)
    (hφ : φ ≫ p = q) (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (hQP : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → Q I M →
      P I (M ≫ φ))
    (hPQ : ∀ I (M : NDelta.over.{u} I ⟶ E), M ≫ q = NDelta.overProj.{u} I → P I (M ≫ φ) →
      Q I M) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((predUpleMap φ hQ hP hφ hQP).app K) := by
  let I := (initFunctor n).obj K.unop
  let F := (ihom (NDelta.over.{u} I)).map φ
  have key : ∀ M : NDelta.over.{u} I ⟶ E,
      F.app _ (homVertexEquiv _ E M) = homVertexEquiv _ C (M ≫ φ) := fun M => rfl
  have heq : predAlg q Q I = (predAlg p P I).preimage F := by
    refine le_antisymm ((Subcomplex.image_le_iff _ _ _).1
      ((Subcomplex.image_eq_range _ _).le.trans (range_mapAlg_le φ hφ hQP I))) ?_
    intro Δ s hs
    have h1 : s ∈ (fibre ((ihom (NDelta.over.{u} I)).map q)
        (homVertexEquiv _ _ (NDelta.overProj.{u} I))).obj Δ := by
      show ((ihom _).map q).app Δ s ∈ (Subcomplex.ofSimplex _).obj Δ
      rw [← hφ, CategoryTheory.Functor.map_comp]
      exact hs.1
    refine ⟨h1, fun v => ?_⟩
    obtain ⟨M, hM⟩ := (homVertexEquiv _ E).surjective
      (((ihom (NDelta.over.{u} I)).obj E).map v.op s)
    show Q I ((homVertexEquiv _ E).symm (((ihom (NDelta.over.{u} I)).obj E).map v.op s))
    rw [← hM, Equiv.symm_apply_apply]
    have hv := (predAlg_le_over I _ hs).2 v
    rw [← NatTrans.naturality_apply, ← hM, key] at hv
    have hv' : (M ≫ φ) ≫ p = NDelta.overProj.{u} I ∧ P I (M ≫ φ) := by
      change (homVertexEquiv _ C).symm _ ≫ p = _ ∧ P I ((homVertexEquiv _ C).symm _) at hv
      simpa only [Equiv.symm_apply_apply] using hv
    exact hPQ I M (by rw [← hφ, ← Category.assoc, hv'.1]) hv'.2
  have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Subcomplex.lift _ (range_mapAlg_le (Q := Q) (P := P) φ hφ hQP I)) := by
    have hq := MorphismProperty.of_isPullback (SSet.isPullback_fromPreimage F (predAlg p P I))
      (Canon.rlp_monomorphisms_ihom_map hrlp _)
    have : IsIso (Subcomplex.homOfLE heq.le) := ⟨Subcomplex.homOfLE heq.ge, rfl, rfl⟩
    rw [show Subcomplex.lift _ (range_mapAlg_le (Q := Q) (P := P) φ hφ hQP I) =
      Subcomplex.homOfLE heq.le ≫ (predAlg p P I).fromPreimage F from rfl]
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 hq
  have : Quasicategory (predAlg p P I : SSet.{u}) := quasicategory_inf_fullSubcomplex _ _
  exact rlp_coreMap _ (Canon.rlp_monomorphisms_ihom_map hF _)

end HigherCat.Bridge
