import Canon.Lemmas.Algebra.Homology.BoundedTotal
import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Total complexes of biexact bifunctors

A bicomplex of modules whose columns, and whose columns of horizontal cycles, are acyclic has an
acyclic total complex, with no boundedness: an element has finitely many components, so the
smallest can be removed until one is left.  Hence a bifunctor to modules that is exact in each
variable sends quasi-isomorphisms of unbounded complexes, in either variable, to
quasi-isomorphisms of total complexes.

## Main results

* `HomologicalComplex₂.acyclic_total_of_cycles`
* `CochainComplex.quasiIso_mapBifunctorMap_of_exact`
* `CochainComplex.quasiIso_mapBifunctorMap_of_detect`
-/

universe v u w₁ w₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex₂

variable {R : Type u} [Ring R]
  {K : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
  [K.HasTotal (ComplexShape.up ℤ)]

/-- A bicomplex of modules has acyclic total complex if every column is acyclic and every vertical
cycle killed by the horizontal differential bounds an element killed by it. -/
theorem acyclic_total_of_cycles (h : ∀ p, (K.X p).Acyclic)
    (hker : ∀ (p i j k : ℤ), i + 1 = j → j + 1 = k → ∀ z : (K.X p).X j,
      (K.X p).d j k z = 0 → (K.d p (p + 1)).f j z = 0 →
        ∃ w : (K.X p).X i, (K.X p).d i j w = z ∧ (K.d p (p + 1)).f i w = 0) :
    (K.total (ComplexShape.up ℤ)).Acyclic := by
  intro m
  rw [(K.total _).exactAt_iff' (m - 1) m (m + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = m := ⟨m - 1, sub_add_cancel m 1⟩
  obtain rfl : m - 1 = n := by omega
  have cd (i j : ℤ) (h : i + 1 = j) (p : ℤ) (z : (K.total (ComplexShape.up ℤ)).X i) :
      component K j p (j - p) ((K.total (ComplexShape.up ℤ)).d i j z) =
        (K.d (p - 1) p).f (j - p) (component K i (p - 1) (j - p) z) +
          p.negOnePow • (K.X p).d (i - p) (j - p) (component K i p (i - p) z) :=
    congr($(component_d i j h p) z)
  suffices key : ∀ (N : ℕ) (a b : ℤ) (x : (K.total (ComplexShape.up ℤ)).X m),
      b < a + N → (∀ p, p < a ∨ b < p → component K m p (m - p) x = 0) →
      (K.total _).d m (m + 1) x = 0 → ∃ y, (K.total _).d (m - 1) m y = x by
    obtain ⟨s, hs⟩ := exists_finset_components x
    let B : ℤ := s.sum fun p => |p|
    have hB (p : ℤ) (hp : p ∈ s) : -B ≤ p ∧ p ≤ B := by
      have := Finset.single_le_sum (f := fun p : ℤ => |p|) (fun i _ => abs_nonneg i) hp
      exact abs_le.1 this
    exact key (2 * B.toNat + 1) (-B) B x (by have := Int.self_le_toNat B; push_cast; omega)
      (fun p hp => hs p fun hmem => by have := hB p hmem; omega) hx
  clear hx x
  intro N
  induction N with
  | zero =>
    intro a b x hab hx _
    obtain rfl : x = 0 := eq_zero_of_components x fun p => hx p (by omega)
    exact ⟨0, map_zero _⟩
  | succ N ih =>
    intro a b x hab hxc hx
    let z := component K m a (m - a) x
    have hz : (K.X a).d (m - a) (m + 1 - a) z = 0 := by
      have h1 := cd m (m + 1) rfl a x
      rw [hx, map_zero, show component K m (a - 1) (m + 1 - a) x = 0 by
        rw [show m + 1 - a = m - (a - 1) by omega]; exact hxc _ (by omega), map_zero, zero_add,
        eq_comm, smul_eq_zero_iff_eq] at h1
      exact h1
    obtain ⟨w, hw, hw'⟩ : ∃ w : (K.X a).X (m - 1 - a), (K.X a).d (m - 1 - a) (m - a) w = z ∧
        (b ≤ a → (K.d a (a + 1)).f (m - 1 - a) w = 0) := by
      by_cases hba : b ≤ a
      · have hz' : (K.d a (a + 1)).f (m - a) z = 0 := by
          have h1 := cd m (m + 1) rfl (a + 1) x
          rw [hx, map_zero, show component K m (a + 1) (m - (a + 1)) x = 0 from hxc _ (by omega),
            map_zero, smul_zero, add_zero, show a + 1 - 1 = a by omega,
            show m + 1 - (a + 1) = m - a by omega] at h1
          exact h1.symm
        obtain ⟨w, hw, hw'⟩ := hker a (m - 1 - a) (m - a) (m + 1 - a) (by omega) (by omega) z hz hz'
        exact ⟨w, hw, fun _ => hw'⟩
      · have h1 := (K.X a).exactAt_iff' (m - 1 - a) (m - a) (m + 1 - a)
          (by simp; omega) (by simp; omega)
        obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 (h1.1 (h a (m - a))) z hz
        exact ⟨w, hw, fun hba' => absurd hba' hba⟩
    let u := summandι K a (m - 1 - a) (m - 1) (by omega) (a.negOnePow • w)
    have hxc' : ∀ p, p < a + 1 ∨ b < p →
        component K m p (m - p) (x - (K.total _).d (m - 1) m u) = 0 := by
      intro p hp
      rw [map_sub, cd (m - 1) m (sub_add_cancel m 1) p]
      rcases eq_or_ne p a with rfl | hpa
      · rw [component_summandι_ne _ _ _ _ _ _ (by omega), map_zero, zero_add,
          component_summandι_self, Units.smul_def, Units.smul_def, map_zsmul, smul_smul,
          Int.units_coe_mul_self, one_smul, hw, sub_self]
      rw [hxc p (by omega), component_summandι_ne _ _ _ _ _ _ (Ne.symm hpa), map_zero, smul_zero,
        add_zero]
      rcases eq_or_ne p (a + 1) with rfl | hpa'
      · rw [show a + 1 - 1 = a by omega, show m - (a + 1) = m - 1 - a by omega,
          component_summandι_self, Units.smul_def, map_zsmul, hw' (by omega), smul_zero, sub_zero]
      · rw [component_summandι_ne _ _ _ _ _ _ (by omega), map_zero, sub_zero]
    obtain ⟨y, hy⟩ := ih (a + 1) b (x - (K.total _).d (m - 1) m u) (by push_cast at hab; omega)
      hxc' (by
        rw [map_sub, hx, zero_sub, neg_eq_zero]
        exact congr($((K.total _).d_comp_d (m - 1) m (m + 1)) u))
    exact ⟨y + u, by rw [map_add, hy, sub_add_cancel]⟩

end HomologicalComplex₂

namespace CochainComplex

open HomologicalComplex

variable {R : Type u} [Ring R] {A : Type u₁} [Category.{w₁} A] [Abelian A]
  {B : Type u₂} [Category.{w₂} B] [Abelian B] (F : A ⥤ B ⥤ ModuleCat.{v} R) [F.Additive]
  [∀ a, (F.obj a).Additive] [∀ a, (F.obj a).PreservesHomology]
  [∀ b, (F.flip.obj b).PreservesHomology]
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ),
    HasMapBifunctor K L F (ComplexShape.up ℤ)]

/-- For a biexact bifunctor the total complex is acyclic when the second complex is. -/
theorem acyclic_mapBifunctor_of_acyclic₂ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (hL : L.Acyclic) : (mapBifunctor K L F (ComplexShape.up ℤ)).Acyclic := by
  have hcol (a : A) : (((F.obj a).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic :=
    fun q => (exactAt_iff _ q).2 (((exactAt_iff _ q).1 (hL q)).map (F.obj a))
  refine HomologicalComplex₂.acyclic_total_of_cycles (fun p => hcol (K.X p))
    fun p i j k hi hj z hz hz' => ?_
  let ι : kernel (K.d p (p + 1)) ⟶ K.X p := kernel.ι _
  have hex : (ShortComplex.mk ι (K.d p (p + 1)) (kernel.condition _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  obtain ⟨z', hz''⟩ :=
    (ShortComplex.moduleCat_exact_iff _).1 (hex.map (F.flip.obj (L.X j))) z hz'
  change (F.map ι).app (L.X j) z' = z at hz''
  have hnat (q q' : ℤ) (y) : (F.map ι).app (L.X q') ((F.obj _).map (L.d q q') y) =
      (F.obj (K.X p)).map (L.d q q') ((F.map ι).app (L.X q) y) :=
    congr($((F.map ι).naturality (L.d q q')) y)
  have hinj : Function.Injective ((F.map ι).app (L.X k)) :=
    (ModuleCat.mono_iff_injective ((F.flip.obj (L.X k)).map ι)).1 inferInstance
  have hz0 : (F.obj _).map (L.d j k) z' = 0 :=
    hinj ((hnat j k z').trans ((congrArg _ hz'').trans (hz.trans (map_zero _).symm)))
  have h1 := (((F.obj (kernel (K.d p (p + 1)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    L).exactAt_iff' i j k (by simp; omega) (by simp; omega)
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 (h1.1 (hcol _ j)) z' hz0
  refine ⟨(F.map ι).app (L.X i) w, ?_, ?_⟩
  · exact (hnat i j w).symm.trans ((congrArg _ hw).trans hz'')
  · change ((F.map ι).app (L.X i) ≫ (F.map (K.d p (p + 1))).app (L.X i)) w = 0
    rw [← NatTrans.comp_app, ← F.map_comp, kernel.condition, F.map_zero]
    rfl

/-- For a biexact bifunctor the total complex is acyclic when the first complex is. -/
theorem acyclic_mapBifunctor_of_acyclic₁ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)
    (hK : K.Acyclic) : (mapBifunctor K L F (ComplexShape.up ℤ)).Acyclic := by
  have : F.flip.Additive := ⟨by intros; ext a; simp [Functor.map_add]⟩
  have : ∀ b, (F.flip.obj b).Additive := fun _ => ⟨by intros; simp [Functor.map_add]⟩
  have : ∀ a, (F.flip.flip.obj a).PreservesHomology := fun a =>
    inferInstanceAs (F.obj a).PreservesHomology
  have : ∀ (L : CochainComplex B ℤ) (K : CochainComplex A ℤ),
      HasMapBifunctor L K F.flip (ComplexShape.up ℤ) := fun L K => inferInstance
  exact fun n => (acyclic_mapBifunctor_of_acyclic₂ F.flip L K hK n).of_iso
    (mapBifunctorFlipIso K L F (ComplexShape.up ℤ))

/-- A biexact bifunctor sends a quasi-isomorphism in the first variable to one. -/
theorem quasiIso_leftMap_of_exact {K K' : CochainComplex A ℤ} (φ : K ⟶ K') [QuasiIso φ]
    (L : CochainComplex B ℤ) : QuasiIso (leftMap F L φ) := by
  rw [quasiIso_iff_acyclic_mappingCone]
  exact fun n => (acyclic_mapBifunctor_of_acyclic₁ F _ L
    ((quasiIso_iff_acyclic_mappingCone φ).1 inferInstance) n).of_iso
      (mapBifunctorConeIso F L φ).symm

/-- **A biexact bifunctor to modules keeps quasi-isomorphisms in both variables.** -/
theorem quasiIso_mapBifunctorMap_of_exact {K K' : CochainComplex A ℤ} (φ : K ⟶ K') [QuasiIso φ]
    {L L' : CochainComplex B ℤ} (ψ : L ⟶ L') [QuasiIso ψ] :
    QuasiIso (mapBifunctorMap φ ψ F (ComplexShape.up ℤ)) := by
  have : F.flip.Additive := ⟨by intros; ext a; simp [Functor.map_add]⟩
  have : ∀ b, (F.flip.obj b).Additive := fun _ => ⟨by intros; simp [Functor.map_add]⟩
  have : ∀ a, (F.flip.flip.obj a).PreservesHomology := fun a =>
    inferInstanceAs (F.obj a).PreservesHomology
  have : ∀ (L : CochainComplex B ℤ) (K : CochainComplex A ℤ),
      HasMapBifunctor L K F.flip (ComplexShape.up ℤ) := fun L K => inferInstance
  have h₁ := quasiIso_leftMap_of_exact F φ L
  have h₂ : QuasiIso (mapBifunctorMap (𝟙 K') ψ F (ComplexShape.up ℤ)) :=
    (quasiIso_iff_of_arrow_mk_iso (leftMap F.flip K' ψ) _
      (Arrow.isoMk (mapBifunctorFlipIso K' L F _) (mapBifunctorFlipIso K' L' F _)
        (mapBifunctorFlipIso_hom_naturality (𝟙 K') ψ F _).symm)).1
      (quasiIso_leftMap_of_exact F.flip ψ K')
  rw [show mapBifunctorMap φ ψ F (ComplexShape.up ℤ) =
      leftMap F L φ ≫ mapBifunctorMap (𝟙 K') ψ F (ComplexShape.up ℤ) from
    HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by simp]
  infer_instance

section Composite

variable {A : Type u₁} [Category.{w₁} A] [Abelian A] {B : Type u₂} [Category.{w₂} B] [Abelian B]
  {D : Type*} [Category D] [Preadditive D] (E : A ⥤ B ⥤ D) [E.Additive] [∀ a, (E.obj a).Additive]
  (G : D ⥤ ModuleCat.{v} R) [G.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
  [∀ L : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    L.HasTotal (ComplexShape.up ℤ)]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    L.HasTotal (ComplexShape.up ℤ)]
  [∀ a, (E.obj a ⋙ G).PreservesHomology] [∀ b, (E.flip.obj b ⋙ G).PreservesHomology]

/-- If a bifunctor followed by a functor that keeps coproducts is biexact, the latter sends the
total map of quasi-isomorphisms to a quasi-isomorphism. -/
theorem quasiIso_map_mapBifunctorMap {K K' : CochainComplex A ℤ} (φ : K ⟶ K') [QuasiIso φ]
    {L L' : CochainComplex B ℤ} (ψ : L ⟶ L') [QuasiIso ψ] :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (mapBifunctorMap φ ψ E (ComplexShape.up ℤ))) := by
  let F' : A ⥤ B ⥤ ModuleCat.{v} R := E ⋙ (Functor.whiskeringRight _ _ _).obj G
  have : F'.Additive := ⟨by intros; ext; simp [F', Functor.map_add]⟩
  have : ∀ a, (F'.obj a).Additive := fun a => inferInstanceAs (E.obj a ⋙ G).Additive
  have : ∀ a, (F'.obj a).PreservesHomology := fun a =>
    inferInstanceAs (E.obj a ⋙ G).PreservesHomology
  have : ∀ b, (F'.flip.obj b).PreservesHomology := fun b =>
    inferInstanceAs (E.flip.obj b ⋙ G).PreservesHomology
  have h := quasiIso_mapBifunctorMap_of_exact F' φ ψ
  let T := E.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  refine (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (HomologicalComplex₂.mapTotalIso G ((T.obj K).obj L))
      (HomologicalComplex₂.mapTotalIso G ((T.obj K').obj L')) ?_)).1 h
  refine HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex₂.total.hom_ext _ fun p q hpq => ?_
  change (HomologicalComplex₂.mapEntries G ((T.obj K).obj L)).ιTotal _ p q n hpq ≫
      (HomologicalComplex₂.totalMapComparison G ((T.obj K).obj L)).f n ≫
        G.map ((mapBifunctorMap φ ψ E (ComplexShape.up ℤ)).f n) =
    ιMapBifunctor K L F' (ComplexShape.up ℤ) p q n hpq ≫
      (mapBifunctorMap φ ψ F' (ComplexShape.up ℤ)).f n ≫
        (HomologicalComplex₂.totalMapComparison G ((T.obj K').obj L')).f n
  erw [HomologicalComplex₂.ι_totalMapComparison_f_assoc]
  refine (G.map_comp _ _).symm.trans ?_
  erw [ι_mapBifunctorMap, ι_mapBifunctorMap_assoc]
  refine ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _))).trans ?_
  exact congrArg (fun f => (F'.map (φ.f p)).app (L.X q) ≫ (F'.obj (K'.X p)).map (ψ.f q) ≫ f)
    (HomologicalComplex₂.ι_totalMapComparison_f G ((T.obj K').obj L') p q n hpq).symm

end Composite

/-- A bifunctor keeps quasi-isomorphisms in both variables if these are detected by functors to
modules that keep coproducts and make it biexact.  The zero morphisms of the two sources may be
given by any instance. -/
theorem quasiIso_mapBifunctorMap_of_detect {A : Type u₁} [Category.{w₁} A]
    {hA : HasZeroMorphisms A} (_ : Abelian A) [CategoryWithHomology A]
    {B : Type u₂} [Category.{w₂} B] {hB : HasZeroMorphisms B} (_ : Abelian B)
    [CategoryWithHomology B] {D : Type*} [Category D] [Preadditive D] [CategoryWithHomology D]
    (E : A ⥤ B ⥤ D) [E.PreservesZeroMorphisms] [∀ a, (E.obj a).PreservesZeroMorphisms]
    [E.Additive] [∀ a, (E.obj a).Additive] {κ : Type*} (G : κ → D ⥤ ModuleCat.{v} R)
    [∀ i, (G i).Additive] [∀ i, ∀ J : Type, PreservesColimitsOfShape (Discrete J) (G i)]
    [∀ L : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    [∀ i a, (E.obj a ⋙ G i).PreservesHomology] [∀ i b, (E.flip.obj b ⋙ G i).PreservesHomology]
    (detect : ∀ {K L : CochainComplex D ℤ} (f : K ⟶ L),
      (∀ i, QuasiIso (((G i).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) → QuasiIso f)
    {K K' : CochainComplex A ℤ} (φ : K ⟶ K') [QuasiIso φ]
    {L L' : CochainComplex B ℤ} (ψ : L ⟶ L') [QuasiIso ψ] :
    QuasiIso (mapBifunctorMap φ ψ E (ComplexShape.up ℤ)) := by
  obtain rfl : hA = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  obtain rfl : hB = Preadditive.preadditiveHasZeroMorphisms := Subsingleton.elim _ _
  exact detect _ fun i => quasiIso_map_mapBifunctorMap E (G i) φ ψ

end CochainComplex
