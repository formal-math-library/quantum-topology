import Canon.AlgebraicGeometry.RanSpace.ChiralHomology
import Canon.Lemmas.ComplementaryLemmas.ChiralHomology.PointRan
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Stable
import Canon.Lemmas.DerivedGeometry.NonzeroDModule
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Tests for chiral homology

The complexes that are the compactly supported cohomology of a D-module form one isomorphism class,
with the mapping property of the left adjoint of the pullback from the point, and direct sums go to
direct sums.  If a prestack has the homology of the point, then the cohomology of a constant D-module
on it is the given complex; for a Ran space this is the chiral homology.  The Ran space of the point
is the point, so that every D-module on it is a complex, and this complex is the chiral homology.
-/

namespace ComplementaryLemmas.ChiralHomologySanity

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack InfinityCat PointRan
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

/-- The identities are universal arrows to a fully faithful functor. -/
theorem isUniversalArrow_id {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    (hG : InfinityCat.IsFullyFaithful G) (d : D _⦋0⦌) : IsUniversalArrow G (Edge.id (G.app _ d)) := by
  intro y
  have face : ∀ i : Fin 2,
      (SSet.mapSpace D d y ◁ stdSimplex.δ i.castSucc) ≫
        (_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) = 𝟙 _ := by
    intro i
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
    refine congrArg (_ ◁ ·) ?_
    refine ((CategoryTheory.Functor.map_comp SSet.stdSimplex _ _).symm.trans ?_).trans
      (CategoryTheory.Functor.map_id SSet.stdSimplex _)
    exact congrArg _ (by fin_cases i <;> decide)
  have h₂ : (SSet.mapSpace D d y ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫
      (_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) = fst _ _ ≫ ι₀ := by
    ext m p
    · rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      change Fin.predAbove (0 : Fin 2)
        ((2 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom p.2 l)) = 0
      generalize SSet.stdSimplex.asOrderHom p.2 l = i
      fin_cases i <;> rfl
  refine ⟨mapSpaceMap G d y, ⟨(_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫
    mapSpaceEval D d y ≫ G, ?_, ?_, ?_⟩, isFullyFaithful_iff.1 hG d y⟩
  · rw [reassoc_of% h₂, MapSpace.ι₀_eval_assoc, const_comp, comp_const,
      RepresentableExamples.snd_id_edge]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapSpaceEval D d y ≫ G)
      (face 0)).trans (Category.id_comp _))
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapSpaceEval D d y ≫ G)
      (face 1)).trans (Category.id_comp _))).trans (whiskerRight_mapSpaceMap_comp_eval G d y).symm

theorem exists_app_eq {C D : SSet.{u}} (f : C ⟶ D) [IsIso f] (d : D _⦋0⦌) : ∃ c, f.app _ c = d :=
  ⟨(inv f).app _ d, ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id f) (op ⦋0⦌)) d⟩

/-- The objects that receive a universal arrow from a given one form one isomorphism class. -/
theorem exists_isUniversalArrow_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {c : C _⦋0⦌} {d d' : D _⦋0⦌} (h : ∃ e : Edge c (G.app _ d), IsUniversalArrow G e) :
    (∃ e : Edge c (G.app _ d'), IsUniversalArrow G e) ↔ Nonempty (hoObj d ≅ hoObj d') := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun ⟨e', he'⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · obtain ⟨γ, hγ, -⟩ := he.exists_iso he'
    exact ⟨@asIso _ _ _ _ _ hγ⟩
  · obtain ⟨γ, hγ⟩ := TwoCells.exists_homMk_eq i.hom
    obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (γ.map G).toTruncated)
    have : IsIso (HomotopyCategory.homMk γ.toTruncated) := hγ ▸ i.isIso_hom
    exact ⟨e', he.of_homMk_eq γ he'.symm⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k]

theorem quasicategory_dmod (Y : Prestack k) : Quasicategory (DMod Y : SSet.{u + 1}) :=
  (LinearSheaves.isStableCategory_qcoh (deRham Y)).quasicategory

/-- The pullback of complexes to D-modules on a prestack. -/
noncomputable abbrev constant (Y : Prestack k) : (DMod (point k) : SSet.{u + 1}) ⟶ DMod Y :=
  (DMod.functor k).map (toPoint Y).op

/-- A D-module in the homotopy category of D-modules. -/
noncomputable abbrev ho {Y : Prestack k} (B : (DMod Y : SSet.{u + 1}) _⦋0⦌) :
    ((truncation 2).obj (DMod Y : SSet.{u + 1})).HomotopyCategory := HomotopyCategory.mk B

/-- The pullback of complexes to D-modules on a prestack, on the homotopy categories. -/
noncomputable abbrev hoConstant (Y : Prestack k) :
    ((truncation 2).obj (DMod (point k) : SSet.{u + 1})).HomotopyCategory ⥤
    ((truncation 2).obj (DMod Y : SSet.{u + 1})).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (constant Y))

section compactDeRhamCohomology

variable {Y : Prestack k} {F : (DMod Y : SSet.{u + 1}) _⦋0⦌}
  {V W : (DMod (point k) : SSet.{u + 1}) _⦋0⦌}

/-- The complexes that are the compactly supported cohomology of a D-module form one isomorphism
class. -/
theorem isCompactDeRhamCohomology_iff (h : IsCompactDeRhamCohomology F V) :
    IsCompactDeRhamCohomology F W ↔ Nonempty (ho V ≅ ho W) :=
  have := quasicategory_dmod (point k)
  have := quasicategory_dmod Y
  exists_isUniversalArrow_iff h

/-- The maps from the compactly supported cohomology of `F` to a complex are, up to homotopy, the
maps from `F` to the constant D-module of this complex. -/
theorem exists_bijective (h : IsCompactDeRhamCohomology F V) :
    ∃ b : ho F ⟶ (hoConstant Y).obj (ho V), ∀ W,
      Function.Bijective fun g : ho V ⟶ W => b ≫ (hoConstant Y).map g := by
  have := quasicategory_dmod (point k)
  have := quasicategory_dmod Y
  obtain ⟨e, he⟩ := h
  exact ⟨_, fun W => he.bijective_homMk W.as.as⟩

/-- The compactly supported cohomology takes direct sums, finite or not, to direct sums. -/
theorem exists_isColimit {I : Type*} {F : I → (DMod Y : SSet.{u + 1}) _⦋0⦌}
    {F' : (DMod Y : SSet.{u + 1}) _⦋0⦌} {V : I → (DMod (point k) : SSet.{u + 1}) _⦋0⦌}
    {V' : (DMod (point k) : SSet.{u + 1}) _⦋0⦌} (h : ∀ i, IsCompactDeRhamCohomology (F i) (V i))
    (h' : IsCompactDeRhamCohomology F' V') (c : ∀ i, ho (F i) ⟶ ho F')
    (hc : IsColimit (Cofan.mk _ c)) :
    ∃ c' : ∀ i, ho (V i) ⟶ ho V', Nonempty (IsColimit (Cofan.mk _ c')) := by
  choose b hb using fun i => exists_bijective (h i)
  obtain ⟨b', hb'⟩ := exists_bijective h'
  choose c' hc' using fun i => (hb i _).2 (c i ≫ b')
  have key (s : Cofan fun i => ho (V i)) (g : ho V' ⟶ s.pt) (i : I) :
      b i ≫ (hoConstant Y).map (c' i ≫ g) = c i ≫ b' ≫ (hoConstant Y).map g := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (hc' i)
  choose d hd using fun s : Cofan fun i => ho (V i) =>
    (hb' s.pt).2 (Cofan.IsColimit.desc hc fun i => b i ≫ (hoConstant Y).map (s.inj i))
  refine ⟨c', ⟨Cofan.IsColimit.mk _ d (fun s i => (hb i _).1 ?_) fun s g hg => (hb' _).1 ?_⟩⟩
  · refine (key s (d s) i).trans ?_
    exact (congrArg (c i ≫ ·) (hd s)).trans (Cofan.IsColimit.fac hc _ i)
  · refine (Cofan.IsColimit.hom_ext hc _ _ fun i => ?_).trans (hd s).symm
    refine (key s g i).symm.trans (.trans ?_ (Cofan.IsColimit.fac hc _ i).symm)
    exact congrArg (b i ≫ (hoConstant Y).map ·) (hg i)

/-- A prestack has the homology of the point if the pullback of complexes to it is fully faithful.
Then the compactly supported cohomology of a constant D-module is the given complex and no other. -/
theorem isCompactDeRhamCohomology_constant_iff (h : InfinityCat.IsFullyFaithful (constant Y)) :
    IsCompactDeRhamCohomology ((constant Y).app _ V) W ↔ Nonempty (ho V ≅ ho W) :=
  have := quasicategory_dmod (point k)
  have := quasicategory_dmod Y
  isCompactDeRhamCohomology_iff ⟨Edge.id _, isUniversalArrow_id h V⟩

theorem isIso_constant (h : IsIso (toPoint Y)) : IsIso (constant Y) :=
  inferInstanceAs (IsIso ((DMod.functor k).map (toPoint Y).op))

/-- A prestack that is the point has the homology of the point. -/
theorem isFullyFaithful_constant (h : IsIso (toPoint Y)) :
    InfinityCat.IsFullyFaithful (constant Y) :=
  have := quasicategory_dmod (point k)
  have := quasicategory_dmod Y
  have := isIso_constant h
  (isEquivalence_of_isIso_map (constant Y)).isFullyFaithful_mapSpace

end compactDeRhamCohomology

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {V W : (DMod (point k) : SSet.{u + 1}) _⦋0⦌}

/-- If the Ran space has the homology of the point, the chiral homology of a constant D-module is
the given complex and no other. -/
theorem isChiralHomology_constant_iff (h : InfinityCat.IsFullyFaithful (constant (ranSpace X))) :
    IsChiralHomology X ((constant (ranSpace X)).app _ V) W ↔ Nonempty (ho V ≅ ho W) :=
  isCompactDeRhamCohomology_constant_iff h

/-- The chiral homology takes direct sums, finite or not, to direct sums. -/
theorem exists_isColimit_of_isChiralHomology {I : Type*}
    {B : I → (DMod (ranSpace X) : SSet.{u + 1}) _⦋0⦌} {B' : (DMod (ranSpace X) : SSet.{u + 1}) _⦋0⦌}
    {V : I → (DMod (point k) : SSet.{u + 1}) _⦋0⦌} {V' : (DMod (point k) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, IsChiralHomology X (B i) (V i)) (h' : IsChiralHomology X B' V')
    (c : ∀ i, ho (B i) ⟶ ho B') (hc : IsColimit (Cofan.mk _ c)) :
    ∃ c' : ∀ i, ho (V i) ⟶ ho V', Nonempty (IsColimit (Cofan.mk _ c')) :=
  exists_isColimit h h' c hc

/-- Over the point a D-module on the Ran space is a complex, and this is its chiral homology. -/
theorem exists_isChiralHomology_pointScheme
    (B : (DMod (ranSpace (pointScheme k)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ V, (constant (ranSpace (pointScheme k))).app _ V = B ∧
      IsChiralHomology (pointScheme k) B V := by
  have := isIso_constant (isIso_toPoint_ranSpace (k := k))
  obtain ⟨V, rfl⟩ := exists_app_eq (constant (ranSpace (pointScheme k))) B
  exact ⟨V, rfl, (isChiralHomology_constant_iff
    (isFullyFaithful_constant isIso_toPoint_ranSpace)).2 ⟨Iso.refl _⟩⟩

/-- Not every complex is the chiral homology: over the point, zero is not that of a D-module other
than zero. -/
theorem not_isChiralHomology_zero {V Z : (DMod (point k) : SSet.{u + 1}) _⦋0⦌}
    (hV : ¬ IsZeroVertex (DMod (point k) : SSet.{u + 1}) V)
    (hZ : IsZeroVertex (DMod (point k) : SSet.{u + 1}) Z) :
    ¬ IsChiralHomology (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))
      (((DMod.functor k).map (toPoint (ranSpace (Over.mk (𝟙 _)))).op).app _ V) Z := fun h => by
  have := quasicategory_dmod (point k)
  obtain ⟨i⟩ := (isChiralHomology_constant_iff
    (isFullyFaithful_constant isIso_toPoint_ranSpace)).1 h
  exact hV (isZeroVertex_of_iso i.symm hZ)

end ComplementaryLemmas.ChiralHomologySanity
