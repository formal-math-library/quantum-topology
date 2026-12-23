/-
Compact sections from finite totalisations.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Bound
import Canon.Lemmas.DerivedGeometry.SupportConditions.TotalisationOfResolutionColimit
import Canon.Lemmas.InfinityCat.CompactObjects.HomCommutesCompact
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Maps out of a resolved object commute with filtered colimits

Let `x` have a levelwise resolution whose terms have the property that maps out of them commute
with a filtered cocone. If the complexes of maps out of the terms into the values and into the
vertex are exact beyond a stage `N`, maps out of `x` commute with the cocone: they are the image
of stage `N + 1` of the totalisation tower in stage `N`, and both stages commute.

The complexes are exact beyond `N` as soon as they are the cochains of nerve modules whose
cohomology vanishes above `N`.

## Main results

* `CategoryTheory.Pretriangulated.ResolutionTower.homCommutes_shift`: the statement above.
* `DerivedGeometry.SupportConditions.exists_comp_of_cochains`: exactness from cochains.
* `InfinityCat.isCardinalCompact_of_resolutionTower`: for an object of a stable infinity-category
  mapped fully faithfully to a triangulated category with a resolution by terms that represent
  compact values, this makes the object compact.
* `InfinityCat.isCardinalCompact_of_cartesianCochains`: the same from cartesian nerve modules over
  an admissible nerve.
-/

universe w v v' v₁ u u' u₁

noncomputable section

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated (HomCommutes)

namespace CategoryTheory.Pretriangulated.ResolutionTower

open DerivedGeometry.SupportConditions DerivedGeometry.SupportConditions.TotalisationTower

variable {S : Type u} [Category.{v} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  {J : Type w} {E : J → Type u'} [∀ j, Category.{v'} (E j)] [∀ j, Preadditive (E j)]
  [∀ j, HasZeroObject (E j)] [∀ j, HasShift (E j) ℤ]
  [∀ j (n : ℤ), (shiftFunctor (E j) n).Additive] [∀ j, Pretriangulated (E j)]
  {G : ∀ j, S ⥤ E j} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  {x : S} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ x}
  {I : Type v} [SmallCategory I] [IsFiltered I] {T : Type u₁} [Category.{v₁} T]
  {D : I ⥤ T} {c : Cocone D} (Φ : T ⥤ S)

/-- **Maps out of a resolved object commute with a filtered cocone** if those out of the terms do
and the complexes of maps out of the terms are exact beyond some stage. -/
theorem homCommutes_shift [HasColimitsOfShape (Discrete ℕ) S]
    [∀ j, PreservesColimitsOfShape (Discrete ℕ) (G j)] (R : ResolutionTower G P x d e)
    (hG : ∀ {A B : S} (f : A ⟶ B), (∀ j, IsIso ((G j).map f)) → IsIso f)
    (hd : ∀ n, d (n + 1) ≫ d n = 0) {N : ℕ}
    (hP : ∀ s (j : ℤ), HomCommutes (Φ ⋙ shiftFunctor S j) c (P s))
    (hex : ∀ (t : T) s (j : ℤ), N ≤ s → ∀ f : P (s + 1) ⟶ (Φ.obj t)⟦j⟧,
      d (s + 1) ≫ f = 0 → ∃ g, d s ≫ g = f)
    (i : ℤ) : HomCommutes (Φ ⋙ shiftFunctor S i) c x := by
  have hexact : ∀ t : T, (ofResolution R (Φ.obj t)).IsExactAbove N := fun t =>
    isExactAbove_ofResolution R hd (hex t)
  have h := (nonempty_isColimit_iff_exists _).1 (nonempty_isColimit_hom R hG (Φ.mapCocone c)
    (fun n j => (nonempty_isColimit_iff_exists _).2
      ⟨fun f => (hP n j).1 f, fun k g hg => (hP n j).2 k g hg⟩)
    (fun k => hexact _) (hexact _) i)
  exact ⟨fun f => h.1 f, fun k g hg => h.2 k g hg⟩

end CategoryTheory.Pretriangulated.ResolutionTower

namespace DerivedGeometry.SupportConditions

/-- A complex of maps that is a given cochain complex, as that of a nerve module, is exact where
the cohomology of the latter vanishes. -/
theorem exists_comp_of_cochains {S : Type u₁} [Category.{v} S] [Preadditive S] {P : ℕ → S}
    {d : ∀ n, P (n + 1) ⟶ P n} {y : S} {K : CochainComplex AddCommGrpCat.{u} ℕ}
    (eM : ∀ n, K.X n ≃+ (P n ⟶ y))
    (heM : ∀ n z, eM (n + 1) (K.d n (n + 1) z) = d n ≫ eM n z) {N : ℕ}
    (hN : ∀ i, N < i → IsZero (K.homology i)) {s : ℕ} (hs : N ≤ s)
    (f : P (s + 1) ⟶ y) (hf : d (s + 1) ≫ f = 0) : ∃ g, d s ≫ g = f := by
  obtain ⟨z, rfl⟩ := (eM (s + 1)).surjective f
  have hz : K.d (s + 1) (s + 2) z = 0 :=
    (eM (s + 2)).injective ((heM (s + 1) z).trans (hf.trans (map_zero _).symm))
  have hK : (K.sc' s (s + 1) (s + 2)).Exact :=
    (K.exactAt_iff' s (s + 1) (s + 2) (by simp) (by simp)).1
      ((K.exactAt_iff_isZero_homology _).2 (hN _ (Nat.lt_succ_of_le hs)))
  obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).1 hK z hz
  exact ⟨eM s w, (heM s w).symm.trans (congrArg _ hw)⟩

end DerivedGeometry.SupportConditions

namespace CategoryTheory.Triangulated.HomCommutes

variable {J : Type u₁} [Category.{v₁} J] {T : Type u} [Category.{v} T] {D : J ⥤ T} {c : Cocone D}
  {C : Type u'} [Category.{v'} C] [Preadditive C] {C' : Type w} [Category.{v'} C'] [Preadditive C']

/-- Maps out of a representing object commute with the cocone when those out of the represented
one do after applying the functor. -/
theorem of_universalArrow {Φ : T ⥤ C} (G : C ⥤ C') [G.Additive] {x : C} {y : C'}
    (η : y ⟶ G.obj x) (hη : ∀ z : C, Function.Bijective fun f : x ⟶ z => η ≫ G.map f)
    (h : HomCommutes (Φ ⋙ G) c y) : HomCommutes Φ c x := by
  refine ⟨fun f => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, g, hg⟩ := h.1 (η ≫ G.map f)
    obtain ⟨g', rfl⟩ := (hη _).2 g
    exact ⟨k, g', (hη _).1 (by simpa using hg)⟩
  · obtain ⟨k', l, hl⟩ := h.2 k (η ≫ G.map g) (by
      change (η ≫ G.map g) ≫ G.map (Φ.map (c.ι.app k)) = 0
      rw [Category.assoc, ← G.map_comp, hg, G.map_zero, comp_zero])
    exact ⟨k', l, (hη _).1 (by simpa using hl)⟩

/-- A fully faithful functor reflects the property. -/
theorem of_fullyFaithful {Φ : T ⥤ C} (G : C ⥤ C') [G.Additive] [G.Full] [G.Faithful] {x : C}
    (h : HomCommutes (Φ ⋙ G) c (G.obj x)) : HomCommutes Φ c x :=
  of_universalArrow G (𝟙 _) (fun z => by
    simp only [Category.id_comp]
    exact ⟨G.map_injective, G.map_surjective⟩) h

end CategoryTheory.Triangulated.HomCommutes

namespace InfinityCat

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

section

variable {C : SSet.{u}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]

/-- The shifts of a compact object of a stable infinity-category are compact. -/
theorem isCardinalCompact_shift (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
    (hC : IsStableCategory C) (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {x : C _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} Cardinal.aleph0 x) (n : ℤ) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 ((hoObj x)⟦n⟧).as.as := by
  let K : ObjectProperty (hoFunctor.obj C) :=
    fun X => SSet.IsCardinalCompact.{w} Cardinal.aleph0 X.as.as
  have : K.IsClosedUnderIsomorphisms :=
    ⟨fun {X Y} e hX => isCardinalCompact_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hX⟩
  have hsucc : ∀ X, K X ↔ K (X⟦(1 : ℤ)⟧) := fun X => by
    obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, hy⟩ := exists_isSuspension hC a
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
    have h₁ : K (hoObj a) ↔ K (hoObj y) := isCardinalCompact_iff_of_isSuspension hC hp hy
    exact h₁.trans (K.prop_iff_of_iso e.symm)
  have hadd : ∀ (a b : ℤ), a + 1 = b → (K ((hoObj x)⟦a⟧) ↔ K ((hoObj x)⟦b⟧)) := fun a b h =>
    (hsucc _).trans
      (K.prop_iff_of_iso ((shiftFunctorAdd' _ a 1 b h).app (hoObj x)).symm)
  suffices h : K ((hoObj x)⟦n⟧) from h
  induction n using Int.induction_on with
  | zero => exact (K.prop_iff_of_iso ((shiftFunctorZero _ ℤ).app (hoObj x))).2 hx
  | succ n ih => exact (hadd n _ rfl).1 ih
  | pred n ih => exact (hadd (-(n : ℤ) - 1) (-(n : ℤ)) (by omega)).2 ih

end

variable {C : SSet.{u}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
  [Preadditive (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  {J : Type w} {B : J → SSet.{u}} [∀ j, Quasicategory (B j)]
  [∀ j, HasShift (hoFunctor.obj (B j)) ℤ] [∀ j, Preadditive (hoFunctor.obj (B j))]
  [∀ j, HasZeroObject (hoFunctor.obj (B j))]
  [∀ j (n : ℤ), (shiftFunctor (hoFunctor.obj (B j)) n).Additive]
  [∀ j, Pretriangulated (hoFunctor.obj (B j))]
  {S : Type u₁} [Category.{u} S] [Preadditive S] [HasZeroObject S] [HasShift S ℤ]
  [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  [Limits.HasColimitsOfShape (Discrete ℕ) S]
  {G : ∀ j, S ⥤ hoFunctor.obj (B j)} [∀ j, (G j).CommShift ℤ] [∀ j, (G j).IsTriangulated]
  [∀ j, Limits.PreservesColimitsOfShape (Discrete ℕ) (G j)]
  {Φ : hoFunctor.obj C ⥤ S} [Φ.Additive] [Φ.Full] [Φ.Faithful] [Φ.CommShift ℤ]

/-- **Compactness from a resolution.**  Let the homotopy category of a stable infinity-category
`C` map fully faithfully to a triangulated category with jointly conservative values, induced by
maps `v j` that preserve filtered colimits.  If `x` has a resolution whose terms represent maps
out of compact values and the complexes of maps out of the terms are exact beyond one stage, `x`
is compact. -/
theorem isCardinalCompact_of_resolutionTower
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
    (hcol : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hG : ∀ {A A' : S} (f : A ⟶ A'), (∀ j, IsIso ((G j).map f)) → IsIso f)
    (φB : ∀ j, SuspensionIso (B j) (shiftFunctor (hoFunctor.obj (B j)) (1 : ℤ)))
    (hB : ∀ j, IsStableCategory (B j))
    (hBcol : ∀ j, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (B j))
    (v : ∀ j, C ⟶ B j) (hv : ∀ j, PreservesFilteredColimits.{u'} (v j))
    (eG : ∀ j, Φ ⋙ G j ≅ Truncated.mapHomotopyCategory ((truncation 2).map (v j)))
    {x : C _⦋0⦌} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ Φ.obj (hoObj x)}
    (R : ResolutionTower G P (Φ.obj (hoObj x)) d e) (hd : ∀ n, d (n + 1) ≫ d n = 0)
    (lv : ℕ → J) (y : ∀ s, (B (lv s)) _⦋0⦌)
    (hy : ∀ s, SSet.IsCardinalCompact.{u'} Cardinal.aleph0 (y s))
    (η : ∀ s, hoObj (y s) ⟶ (G (lv s)).obj (P s))
    (hη : ∀ s (F : S), Function.Bijective fun f : P s ⟶ F => η s ≫ (G (lv s)).map f)
    {N : ℕ} (hex : ∀ (X : hoFunctor.obj C) s (j : ℤ), N ≤ s →
      ∀ f : P (s + 1) ⟶ (Φ.obj X)⟦j⟧, d (s + 1) ≫ f = 0 → ∃ g, d s ≫ g = f) :
    SSet.IsCardinalCompact.{u'} Cardinal.aleph0 x := by
  refine isCardinalCompact_aleph0_of_homCommutes φ hC hcol fun K hKs hK h p hh n => ?_
  have := hK.1
  have := isFilteredOrEmpty_homotopyCategory hK
  obtain ⟨k₀⟩ := SSet.IsCardinalFiltered.nonempty_vertex le_rfl hK
  have : IsFiltered ((truncation 2).obj K).HomotopyCategory :=
    { nonempty := ⟨Truncated.HomotopyCategory.mk k₀⟩ }
  refine (HomCommutes.comp_iff (L := shiftFunctor (hoFunctor.obj C) n)
    (R := shiftFunctor (hoFunctor.obj C) (-n))
    (shiftEquiv' _ n (-n) (by omega)).toAdjunction (𝟭 _)).1 ?_
  refine .of_fullyFaithful Φ (.of_natIso ((Φ.commShiftIso (-n)).symm ≪≫
      (Functor.isoWhiskerRight (Functor.leftUnitor _) Φ).symm)
    (R.homCommutes_shift Φ hG hd (c := hoCocone h hh.1) (fun s j => ?_) hex (-n)))
  refine .of_universalArrow (G (lv s)) (η s) (hη s) (.of_natIso
    ((Functor.isoWhiskerRight (eG (lv s)) (shiftFunctor _ j)).symm ≪≫ Functor.associator _ _ _ ≪≫
      (Functor.isoWhiskerLeft Φ ((G (lv s)).commShiftIso j)).symm ≪≫
        (Functor.associator _ _ _).symm) ?_)
  obtain ⟨c, hcyl, rfl⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h p rfl hh.1
  have hc : SSet.IsColimitCocone c := InfinityCat.IsColimitCocone.sset (by rwa [hcyl])
  have hTh := (mapsToColimit_iff_isColimitCocone (v (lv s)) c).1 (hv (lv s) K hKs _ c hK hc)
  rw [hcyl] at hTh
  refine (homCommutes_mapHomotopyCategory_comp_iff (v (lv s))
    (shiftFunctor (hoFunctor.obj (B (lv s))) j) hh.1 hTh.1).2 ?_
  refine .of_natIso (Functor.leftUnitor _) ((HomCommutes.comp_iff
    (L := shiftFunctor (hoFunctor.obj (B (lv s))) (-j))
    (R := shiftFunctor (hoFunctor.obj (B (lv s))) j)
    (shiftEquiv' _ (-j) j (by omega)).toAdjunction (𝟭 _)).2 ?_)
  let : Preadditive ((truncation 2).obj (B (lv s))).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj (B (lv s))))
  have hys := isCardinalCompact_shift (φB (lv s)) (hB _) (hBcol _) (hy s) (-j)
  obtain ⟨a, ha⟩ : ∃ a : (B (lv s)) _⦋0⦌, hoObj a = (hoObj (y s))⟦(-j)⟧ :=
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj (B (lv s))) _
  rw [← ha] at hys ⊢
  exact homCommutes_of_isCardinalCompact hK hTh hys

open DerivedGeometry.SupportConditions in
/-- **Compactness from cartesian modules.**  The exactness asked above holds when the maps out of
the terms into every object are the cochains of cartesian modules over one admissible nerve, whose
cohomological dimension is finite. -/
theorem isCardinalCompact_of_cartesianCochains
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
    (hcol : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hG : ∀ {A A' : S} (f : A ⟶ A'), (∀ j, IsIso ((G j).map f)) → IsIso f)
    (φB : ∀ j, SuspensionIso (B j) (shiftFunctor (hoFunctor.obj (B j)) (1 : ℤ)))
    (hB : ∀ j, IsStableCategory (B j))
    (hBcol : ∀ j, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (B j))
    (v : ∀ j, C ⟶ B j) (hv : ∀ j, PreservesFilteredColimits.{u'} (v j))
    (eG : ∀ j, Φ ⋙ G j ≅ Truncated.mapHomotopyCategory ((truncation 2).map (v j)))
    {x : C _⦋0⦌} {P : ℕ → S} {d : ∀ n, P (n + 1) ⟶ P n} {e : P 0 ⟶ Φ.obj (hoObj x)}
    (R : ResolutionTower G P (Φ.obj (hoObj x)) d e) (hd : ∀ n, d (n + 1) ≫ d n = 0)
    (lv : ℕ → J) (y : ∀ s, (B (lv s)) _⦋0⦌)
    (hy : ∀ s, SSet.IsCardinalCompact.{u'} Cardinal.aleph0 (y s))
    (η : ∀ s, hoObj (y s) ⟶ (G (lv s)).obj (P s))
    (hη : ∀ s (F : S), Function.Bijective fun f : P s ⟶ F => η s ≫ (G (lv s)).map f)
    {U : FintypeCat.{0} ⥤ CommRingCat.{v'}} {m : ℕ} (hU : IsAdmissible U m)
    (hM : ∀ (X : hoFunctor.obj C) (j : ℤ), ∃ M : NerveModule U, NerveModule.IsCartesian M ∧
      ∃ eM : ∀ n, ((NerveModule.cochains U).obj M).X n ≃+ (P n ⟶ (Φ.obj X)⟦j⟧),
        ∀ n z, eM (n + 1) (((NerveModule.cochains U).obj M).d n (n + 1) z) = d n ≫ eM n z) :
    SSet.IsCardinalCompact.{u'} Cardinal.aleph0 x := by
  obtain ⟨N, hN⟩ := hU.exists_bound
  refine isCardinalCompact_of_resolutionTower φ hC hcol hG φB hB hBcol v hv eG R hd lv y hy η hη
    (N := N) fun X s j hs => ?_
  obtain ⟨M, hMc, eM, heM⟩ := hM X j
  exact exists_comp_of_cochains eM heM (hN M hMc) hs

end InfinityCat

end
