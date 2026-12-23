/-
Existence of the Γ-object of composite algebras of rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.AlgImages
import Canon.Lemmas.HigherCat.AlgRowsObjects

/-!
# Existence of the `Γ`-object of composite algebras in rows

Let the rows be symmetric monoidal, let the degeneracies from the row at `(0, …, 0)` keep
coCartesian edges and let this row have good relative tensor products.  Its composite algebras
are stable under restriction along maps of shapes and under the maps of `Γ`, so the chains of
their images in all rows form a `Γ`-object in uple simplicial spaces.

## Main results

* `HigherCat.Bridge.exists_functor_range_eq`
* `HigherCat.Bridge.exists_predStable_deltaPower`
* `HigherCat.Bridge.exists_isAlgRows`
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift whiskerRight_fst whiskerRight_fst_assoc
  whiskerRight_snd whiskerRight_snd_assoc)
open InfinityCat.Rectification
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- A family of simplicial subsets of the levels of a functor to uple spaces which is stable
under all maps is the family of the images of a levelwise injective natural map. -/
theorem exists_functor_range_eq {J : Type v} [Category.{w} J] {d : ℕ}
    (X : J ⥤ NUpleSimplicialSpace.{u} d)
    (S : ∀ (j : J) (K : Fin d → SimplexCategory), ((X.obj j).obj (op K)).Subcomplex)
    (hK : ∀ (j : J) {K K' : Fin d → SimplexCategory} (f : K ⟶ K'),
      (S j K').image ((X.obj j).map f.op) ≤ S j K)
    (hJ : ∀ {j j' : J} (g : j ⟶ j') K, (S j K).image ((X.map g).app (op K)) ≤ S j' K) :
    ∃ (Y : J ⥤ NUpleSimplicialSpace.{u} d) (ι : Y ⟶ X), ∀ j K,
      Mono ((ι.app j).app (op K)) ∧ Subcomplex.range ((ι.app j).app (op K)) = S j K := by
  choose Y ι hι using fun j => exists_hom_range_eq (S j) (hK j)
  have hle : ∀ {j j' : J} (g : j ⟶ j') K,
      Subcomplex.range ((ι j).app K ≫ (X.map g).app K) ≤
        Subcomplex.range ((ι j').app K) := fun {j j'} g K => by
    obtain ⟨K, rfl⟩ : ∃ K', op K' = K := ⟨K.unop, rfl⟩
    rw [Subcomplex.range_comp, (hι j K).2, (hι j' K).2]
    exact hJ g K
  have : ∀ j (K : (Fin d → SimplexCategory)ᵒᵖ), Mono ((ι j).app K) := fun j K => (hι j K.unop).1
  have hu : ∀ j, Mono (ι j) := fun j => NatTrans.mono_of_mono_app _
  let F : ∀ {j j' : J} (g : j ⟶ j') K, (Y j).obj K ⟶ (Y j').obj K := fun {j j'} g K =>
    Subcomplex.lift _ (hle g K) ≫ inv (Subcomplex.toRange ((ι j').app K))
  have hF : ∀ {j j' : J} (g : j ⟶ j') K, F g K ≫ (ι j').app K = (ι j).app K ≫ (X.map g).app K :=
    fun {j j'} g K => by
      have h : inv (Subcomplex.toRange ((ι j').app K)) ≫ (ι j').app K =
          (Subcomplex.range ((ι j').app K)).ι := by
        rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
      simp only [F, Category.assoc, h, Subcomplex.lift_ι]
  let M : ∀ {j j' : J} (_ : j ⟶ j'), Y j ⟶ Y j' := fun {j j'} g =>
    { app := F g
      naturality := fun K K' f => (cancel_mono ((ι j').app K')).1 (by
        rw [Category.assoc, hF, Category.assoc, (ι j').naturality, reassoc_of% hF]
        exact ((ι j).naturality_assoc f _).trans
          (congrArg ((ι j).app K ≫ ·) ((X.map g).naturality f))) }
  have hM : ∀ {j j' : J} (g : j ⟶ j'), M g ≫ ι j' = ι j ≫ X.map g := fun g =>
    NatTrans.ext (funext (hF g))
  refine ⟨{ obj := Y, map := M, map_id := fun j => ?_, map_comp := fun {j j' j''} g g' => ?_ },
    { app := ι, naturality := fun _ _ g => hM g }, hι⟩
  · rw [← cancel_mono (ι j), hM, X.map_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (ι j''), hM, Category.assoc, hM, ← Category.assoc, hM, X.map_comp,
      Category.assoc]

/-- The chains of equivalences in the image of a simplicial subset under a monomorphism are
the images of those in the simplicial subset. -/
theorem range_core_image {D X X' : SSet.{u}} (A : X.Subcomplex) (f : X ⟶ X') [Mono f] :
    (Subcomplex.range ((core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι)).image
        ((ihom D).map f) =
      Subcomplex.range ((core ((ihom D).obj (A.image f : SSet.{u}))).ι ≫
        (ihom D).map (A.image f).ι) := by
  let r : (A : SSet.{u}) ⟶ (A.image f : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ f) (Subcomplex.image_eq_range _ _).symm.le
  have hr : r ≫ (A.image f).ι = A.ι ≫ f := Subcomplex.lift_ι _ _
  have : ∀ Δ, IsIso (r.app Δ) := fun Δ => (isIso_iff_bijective _).2
    ⟨fun x y h => Subtype.ext ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1
      inferInstance Δ) (congrArg Subtype.val h)),
      fun ⟨_, x, hx, e⟩ => ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  have : IsIso r := NatIso.isIso_of_isIso_app r
  have : IsIso (InfinityCat.coreMap ((ihom D).map r)) :=
    ⟨InfinityCat.coreMap ((ihom D).map (inv r)),
      by rw [← InfinityCat.coreMap_comp, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, InfinityCat.coreMap_id],
      by rw [← InfinityCat.coreMap_comp, ← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id,
        CategoryTheory.Functor.map_id, InfinityCat.coreMap_id]⟩
  have hw : InfinityCat.coreMap ((ihom D).map r) ≫ (core _).ι ≫ (ihom D).map (A.image f).ι =
      ((core ((ihom D).obj (A : SSet.{u}))).ι ≫ (ihom D).map A.ι) ≫ (ihom D).map f :=
    by rw [InfinityCat.coreMap_ι_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, hr,
      CategoryTheory.Functor.map_comp]
  rw [← Subcomplex.range_comp, ← hw, Subcomplex.range_comp,
    Subcomplex.range_eq_top, Subcomplex.image_top]

/-- Composition of two compositions on simplices of maps. -/
theorem ihom_map_app_app (O : SSet.{u}) {A B C : SSet.{u}} (a : A ⟶ B) (b : B ⟶ C)
    {Δ : SimplexCategoryᵒᵖ} (x : ((ihom O).obj A).obj Δ) :
    ((ihom O).map b).app Δ (((ihom O).map a).app Δ x) = ((ihom O).map (a ≫ b)).app Δ x :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((ihom O).map_comp a b) Δ) x).symm

/-- Restriction commutes with composition on simplices of maps. -/
theorem pre_app_ihom_map {O O' A B : SSet.{u}} (F : O' ⟶ O) (ψ : A ⟶ B)
    {Δ : SimplexCategoryᵒᵖ} (x : ((ihom O).obj A).obj Δ) :
    ((MonoidalClosed.pre F).app B).app Δ (((ihom O).map ψ).app Δ x) =
      ((ihom O').map ψ).app Δ (((MonoidalClosed.pre F).app A).app Δ x) :=
  congrArg (fun t : (ihom O).obj A ⟶ (ihom O').obj B => t.app Δ x)
    ((MonoidalClosed.pre F).naturality ψ)

/-- Maps compatible with two pairs of maps send the locus where one pair agrees to the other. -/
theorem image_eqLocus_le {X X' Z Z' : SSet.{u}} {a b : X ⟶ Z} {a' b' : X' ⟶ Z'} (ψ : X ⟶ X')
    (χ : Z ⟶ Z') (ha : ψ ≫ a' = a ≫ χ) (hb : ψ ≫ b' = b ≫ χ) :
    (eqLocus a b).image ψ ≤ eqLocus a' b' := by
  rintro Δ _ ⟨x, hx, rfl⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha Δ) x).trans
    ((congrArg (χ.app Δ) hx).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hb Δ) x).symm)

/-- Restriction keeps the simplices of maps with values in a simplicial subset. -/
theorem image_range_ihom_map_pre_le {O O' B : SSet.{u}} (F : O' ⟶ O) (E : B.Subcomplex) :
    (Subcomplex.range ((ihom O).map E.ι)).image ((MonoidalClosed.pre F).app B) ≤
      Subcomplex.range ((ihom O').map E.ι) := by
  rw [← Subcomplex.range_comp, show (ihom O).map E.ι ≫ (MonoidalClosed.pre F).app B =
    (MonoidalClosed.pre F).app _ ≫ (ihom O').map E.ι from (MonoidalClosed.pre F).naturality _,
    Subcomplex.range_comp]
  exact Subcomplex.image_le_range _ _

/-- Composite algebras in the powers are stable under restriction and under the maps of `Γ`. -/
theorem exists_predStable_deltaPower {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal q) {n : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) :
    (∀ k, PredStable (deltaPower.proj q n k) (DeltaAlg.IsComposite (deltaPower.proj q n k))) ∧
      ∀ {k k' : SegalGamma} (f : k ⟶ k') I (M : NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})),
        M ≫ deltaPower.proj q n k = NDelta.overProj.{u} I →
          DeltaAlg.IsComposite (deltaPower.proj q n k) I M →
            DeltaAlg.IsComposite (deltaPower.proj q n k') I (M ≫ deltaPowerMap q n f) := by
  have hpq : IsDeltaOfSymmetric q (Limits.pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  have hψ := isCategoricalEquivalence_gammaToRelative hq.isCoCartesianFibration n
  have hbar := hasBarColimits_gammaDiagrams_one hq hψ hpq
    fun k D r hr => hgood D r (hpq.of_isUnderlyingMonoidal hr)
  have : ∀ m : SegalGamma, @SSet.InnerFibration ((deltaPowerFunctor q n).obj m) _
      (deltaPower.proj q n m) := innerFibration_deltaPower_proj hq
  have : ∀ m : SegalGamma, SSet.InnerFibration
      ((gammaToRelative q n).app m ≫ diagramBase ((gammaDiagrams q n).obj m)) := fun m => by
    rw [gammaToRelative_diagramBase]
    exact innerFibration_gammaSections hq m
  obtain ⟨h, hmap, -⟩ := exists_predFamily_of_span
    (quasicategory_gammaDiagrams hq) (hasStableFamilies_gammaDiagrams hq hbar hn)
    (isComposite_iff_isStableAlg_gammaDiagrams hq hbar hn)
    (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
    (fun f => deltaPowerMap_proj q n f) (gammaToPower q n) (gammaToRelative q n)
    (fun m => (gammaToPower_proj q n m).trans (gammaToRelative_diagramBase q n m).symm)
    (isCategoricalEquivalence_gammaToPower q n hq.isCoCartesianFibration) hψ
  exact ⟨h, fun f I M hM hc => hmap f I M hM hc⟩

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The chains of algebras of a row are the chains of equivalences of its algebras among all
maps. -/
theorem rowLevel_eq (k : SegalGamma) (u : Fin (n + 1) → SimplexCategory)
    (l : Fin m → SimplexCategory) :
    rowLevel π n k u l = Subcomplex.range
      ((core ((ihom (SSet.stdSimplex.{u}.obj (u (Fin.last n)))).obj
        (rowImage π n k ((initFunctor n).obj u) l : SSet.{u}))).ι ≫
          (ihom _).map (rowImage π n k ((initFunctor n).obj u) l).ι) :=
  range_core_image _ (rowIncl π n k ((initFunctor n).obj u) l)

/-- A map over the base keeps the maps over it. -/
theorem image_fibre_snd_le {O B B' : SSet.{u}} (ψ : B ⟶ B') {p : B ⟶ NDelta.{u} n}
    {p' : B' ⟶ NDelta.{u} n} (h : ψ ≫ p' = p) (x : ((ihom O).obj (NDelta.{u} n)) _⦋0⦌) :
    (fibre ((ihom O).map p) x).image ((ihom O).map ψ) ≤ fibre ((ihom O).map p') x := by
  rintro Δ _ ⟨y, hy, rfl⟩
  show ((ihom O).map ψ ≫ (ihom O).map p').app Δ y ∈ (Subcomplex.ofSimplex _).obj Δ
  rw [← CategoryTheory.Functor.map_comp, h]
  exact hy

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ hdeg

/-- The maps between the rows keep the algebras. -/
theorem image_rowImage_row_le (k : SegalGamma) (I : Fin n → SimplexCategory)
    {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (rowImage π n k I l').image ((ihom (NDelta.over.{u} I)).map
      ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n)) ≤
        rowImage π n k I l := by
  refine image_rowImage_le hπ hdeg _ (image_range_ihom_map_le _ ?_)
    (image_fibre_snd_le _ (whiskerRight_snd _ _) _) fun c => ⟨c, ?_⟩
  · refine image_eqLocus_le _ (𝟙 _) ?_ ?_
    · rw [Category.comp_id, whiskerRight_fst_assoc, ← CategoryTheory.Functor.map_comp]
      exact congrArg (fun t => fst _ _ ≫ (ihom _).map t)
        ((π.naturality w.op).trans (Category.comp_id _))
    · rw [Category.comp_id, whiskerRight_snd_assoc]
  · have e : rowDegeneracy 𝒱 n k l' ≫
        ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n) =
          rowDegeneracy 𝒱 n k l := by
      rw [← MonoidalCategory.comp_whiskerRight, ← CategoryTheory.Functor.map_comp,
        ← Functor.map_comp, ← op_comp]
      exact congrArg (fun g => (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (Quiver.Hom.op g)) ▷
        NDelta.{u} n) (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [ihom_map_app_app, e]

variable (hn : 1 ≤ n)
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r)

include hn hgood

/-- The maps of `Γ` keep the algebras. -/
theorem image_rowImage_gamma_le (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    {k k' : SegalGamma} (f : k ⟶ k') :
    (rowImage π n k I l).image ((ihom (NDelta.over.{u} I)).map
      ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (𝒱.obj (op l)) ▷ NDelta.{u} n)) ≤
        rowImage π n k' I l := by
  let q : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u} := π.app (op (zeroIndex m))
  obtain ⟨-, hmap⟩ := exists_predStable_deltaPower (q := q) (hπ _) hn hgood
  refine image_rowImage_le hπ hdeg _ (image_range_ihom_map_le _ ?_)
    (image_fibre_snd_le _ (whiskerRight_snd _ _) _) fun c => ?_
  · refine image_eqLocus_le _ ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app NFin.{u}) ?_ ?_
    · rw [whiskerRight_fst_assoc, MonoidalClosed.pre_comm_ihom_map, Category.assoc]
      rfl
    · rw [whiskerRight_snd_assoc, Category.assoc]
      exact congrArg (snd _ _ ≫ ·) ((MonoidalClosed.curry_pre_app _ _).trans
        (congrArg MonoidalClosed.curry (gammaUnder_map_whiskerRight_gammaBase n f))).symm
  · have hle := range_mapAlg_le (p := deltaPower.proj q n k') (q := deltaPower.proj q n k)
      (P := DeltaAlg.IsComposite (deltaPower.proj q n k'))
      (Q := DeltaAlg.IsComposite (deltaPower.proj q n k)) (deltaPowerMap q n f)
      (deltaPowerMap_proj q n f) (hmap f) I
    rw [predAlg_isComposite, predAlg_isComposite] at hle
    refine ⟨⟨_, hle _ ⟨c, rfl⟩⟩, ?_⟩
    have e : rowDegeneracy 𝒱 n k l ≫
        ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (𝒱.obj (op l)) ▷ NDelta.{u} n) =
        ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app (𝒱.obj (op (zeroIndex m))) ▷
          NDelta.{u} n) ≫ rowDegeneracy 𝒱 n k' l := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
      exact congrArg (· ▷ NDelta.{u} n)
        ((MonoidalClosed.pre (gammaUnder.{u}.map _)).naturality (𝒱.map (toZero l).op))
    rw [ihom_map_app_app, e, ← ihom_map_app_app,
      ← ihom_map_app_of_comm _ (deltaPowerMap_ι q n f) c.1]
    rfl

/-- Restriction along maps of shapes keeps the algebras. -/
theorem image_rowImage_restrict_le (k : SegalGamma) {I J : Fin n → SimplexCategory} (g : I ⟶ J)
    (l : Fin m → SimplexCategory) :
    (rowImage π n k J l).image
      ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map g)).app (rowBase 𝒱 n k l)) ≤
        rowImage π n k I l := by
  let q : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u} := π.app (op (zeroIndex m))
  obtain ⟨h, -⟩ := exists_predStable_deltaPower (q := q) (hπ _) hn hgood
  let F : NDelta.over.{u} I ⟶ NDelta.over.{u} J := (NDelta.overFunctor.{u} n).map g
  refine image_rowImage_le hπ hdeg ((MonoidalClosed.pre F).app (rowBase 𝒱 n k l))
    (image_range_ihom_map_pre_le F _) ?_ fun c => ?_
  · refine (image_fibre_pre_le F (snd _ _) (NDelta.overProj.{u} J)).trans_eq ?_
    rw [show F ≫ NDelta.overProj.{u} J = NDelta.overProj.{u} I from overFunctor_map_overProj g]
  · have hle := range_restrAlg_le (h k) g
    rw [predAlg_isComposite, predAlg_isComposite] at hle
    refine ⟨⟨_, hle _ ⟨c, rfl⟩⟩, ?_⟩
    rw [pre_app_ihom_map, pre_app_ihom_map]
    rfl

/-- Symmetric monoidal rows with degeneracies keeping coCartesian edges, the one at `(0, …, 0)`
with good relative tensor products, have a `Γ`-object of composite algebras. -/
theorem exists_isAlgRows :
    ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsAlgRows π n Y := by
  let S := fun (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory) =>
    rowLevel π n k ((takeFunctor (n + 1) m).obj K) ((dropFunctor (n + 1) m).obj K)
  suffices h : (∀ (k : SegalGamma) {K K' : Fin (n + 1 + m) → SimplexCategory} (f : K ⟶ K'),
      (S k K').image (((rowsAmbient 𝒱 n).obj k).map f.op) ≤ S k K) ∧
      ∀ {k k' : SegalGamma} (g : k ⟶ k') K,
        (S k K).image (((rowsAmbient 𝒱 n).map g).app (op K)) ≤ S k' K by
    obtain ⟨Y, ι, hι⟩ := exists_functor_range_eq (rowsAmbient 𝒱 n) S h.1 h.2
    exact ⟨Y, ι, hι⟩
  refine ⟨fun k {K K'} f => ?_, fun {k k'} g K => ?_⟩
  all_goals dsimp only [S]
  · let v := (takeFunctor (n + 1) m).map f
    let w := (dropFunctor (n + 1) m).map f
    let ψ := (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n
    have h : (rowImage π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K'))
          ((dropFunctor (n + 1) m).obj K')).image ((ihom _).map ψ ≫
          (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map v))).app _) ≤
        rowImage π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
          ((dropFunctor (n + 1) m).obj K) := by
      refine (Subcomplex.image_comp _ _ _).le.trans ?_
      exact (Subcomplex.image_monotone _ (image_rowImage_row_le hπ hdeg k _ w)).trans
        (image_rowImage_restrict_le hπ hdeg hn hgood k _ _)
    rw [rowsAmbient_obj_map, rowLevel_eq, rowLevel_eq]
    refine le_of_eq_of_le ?_ (image_range_core_ihom_le h
      (SSet.stdSimplex.{u}.map (v (Fin.last n))))
    refine congrArg (Subcomplex.image _) ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((ihom _).map_comp _ _).symm))
  · rw [rowLevel_eq, rowLevel_eq]
    refine le_of_eq_of_le ?_ (image_range_core_ihom_le
      (image_rowImage_gamma_le hπ hdeg hn hgood _ _ g) (𝟙 _))
    refine congrArg (Subcomplex.image _) ?_
    rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
    rfl

end HigherCat.Bridge
