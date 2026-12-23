import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.CechPrestack
import Canon.DerivedGeometry.IntegralTransform.PathReplacement.Sanity
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.DerivedGeometry.CechRealisation
import Canon.Lemmas.DerivedGeometry.EtaleLocalPoints
import Canon.Lemmas.DerivedGeometry.FibrePowerFunctor
import Canon.Lemmas.DerivedGeometry.FibreProductHom
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.InfinityCat.CoherentCoproductCocone
import Canon.Lemmas.InfinityCat.CoherentNerveTransformation
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.RelativeNerveVertices
import Canon.Lemmas.InfinityCat.UniversalMapPoints
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Canon.Published2.RelativeNerve.Fibre
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for the Čech nerve of a map of prestacks

* A map to a fibre power of `f : X ⟶ Y` is a map `b` to `Y` with maps to `X` and paths from `b` to
  their images (`existsUnique_hom`).  Level zero of the Čech nerve is `X`, level one is `X ×_Y X`,
  and one more factor is the fibre product with `f`.
* The Čech nerve is a groupoid object (`isPullback_of_cover`).  It is a Čech nerve of `f` in the
  infinity-category of prestacks (`isCechNerve`), and it is the Čech nerve of Mathlib for the path
  replacement of `f`, which is equivalent to `f` (`nonempty_iso_augmentedCechNerve`).
* On each level the augmentation is the map of the fibre power to `Y`, and it is determined by this.
  Two tuples over one point of `Y` are parts of one tuple (`exists_edge_edge_of_augmentation_eq`).
  It comes from a map of prestacks from the geometric realisation of the Čech nerve
  (`exists_isUniversalMapTo_comp_eq`).  The image consists of the points of `Y` to which the image
  of a point of `X` maps, and `Y` is the realisation exactly when these are all points of `Y`.  For
  derived stacks it is enough that `f` is an étale surjection
  (`isLocalAlong_augmentation_of_etale`).
* The Čech nerve of a map of affine schemes consists of affine schemes.  That of the point over the
  classifying prestack of a group `G` is the bar construction: level `n` has a point for each tuple
  of `n + 1` elements of `G`, and two tuples are joined only if they differ by an element of `G`.
* The disjoint union of the affines of a family of points is their coproduct, also in the
  infinity-category of prestacks (`exists_isColimitCocone`).  For points given by maps
  `f i : Spec (A i) ⟶ Y` it is the disjoint union of the `Spec (A i)`, and its map to `Y` is `f i`
  on `Spec (A i)`.  This determines the map up to equivalence.
* The map from the disjoint union to `Y` is surjective exactly when the family of points is jointly
  surjective, and its fibre powers have a tuple over a point `y` for each family of indices whose
  points map to `y`.
-/

namespace DerivedGeometry.CechPrestackSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}

section FibrePower

variable (f : X ⟶ Y) (n : SimplexCategory)

/-- The map of a fibre power to the base, which belongs to the augmented Čech nerve. -/
noncomputable def toBase : fibrePower f n ⟶ Y :=
  (cechNerve.augmented f).hom.app (op n)

/-- A member of a tuple: a point of `X` with its path. -/
noncomputable def member (a : Fin (n.len + 1)) : fibrePower f n ⟶ Prestack.pathReplacement f :=
  ObjectProperty.homMk (Over.homMk
    { app := fun _ ↦ ↾fun p ↦ p.1.2 a
      naturality := fun _ _ _ ↦ rfl } (by
    ext m p
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.Hom.points_proj (Prestack.pathReplacement.proj f)) m) (p.1.2 a)).symm.trans
      (congrArg (Y.proj.app m) (p.2 a))))

/-- The points of `X` of the members of a tuple. -/
noncomputable def memberPoint (a : Fin (n.len + 1)) : fibrePower f n ⟶ X :=
  member f n a ≫ Prestack.fibreProduct.snd (𝟙 Y) f

/-- The paths of the members of a tuple, from its point of `Y` to the images of these points. -/
noncomputable def memberPath (a : Fin (n.len + 1)) : (fibrePower f n).points ⊗ Δ[1] ⟶ Y.points :=
  Prestack.Hom.points (member f n a) ▷ Δ[1] ≫
    InfinityCat.pathFibreProduct.homotopy (𝟙 Y : Y ⟶ Y).hom f.hom

variable {n}

/-- The paths of all members of a tuple start at its point of the base. -/
theorem member_proj (a : Fin (n.len + 1)) :
    member f n a ≫ Prestack.pathReplacement.proj f = toBase f n := by
  ext1; ext1; ext m p
  exact p.2 a

variable (n)

/-- A map of simplicial sets to a fibre power is a map to the base with maps to the path replacement
over it. -/
theorem existsUnique_points {L : SSet.{u + 1}} (b : L ⟶ Y.points)
    (x : Fin (n.len + 1) → (L ⟶ (Prestack.pathReplacement f).points))
    (hx : ∀ a, x a ≫ Prestack.Hom.points (Prestack.pathReplacement.proj f) = b) :
    ∃! g : L ⟶ (fibrePower f n).points, g ≫ Prestack.Hom.points (toBase f n) = b ∧
      ∀ a, g ≫ Prestack.Hom.points (member f n a) = x a := by
  refine ⟨{ app := fun m ↦ ↾fun z ↦ ⟨(b.app m z, fun a ↦ (x a).app m z), fun a ↦
              ConcreteCategory.congr_hom (NatTrans.congr_app (hx a) m) z⟩
            naturality := fun m m' φ ↦ ?_ }, ⟨rfl, fun _ ↦ rfl⟩, fun g hg ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact NatTrans.naturality_apply b φ z
    · exact NatTrans.naturality_apply (x a) φ z
  · ext m z
    refine Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg.1 m) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hg.2 a) m) z

/-- A map to a fibre power is a map to the base with maps to the path replacement over it. -/
theorem existsUnique_lift (b : Z ⟶ Y) (x : Fin (n.len + 1) → (Z ⟶ Prestack.pathReplacement f))
    (hx : ∀ a, x a ≫ Prestack.pathReplacement.proj f = b) :
    ∃! g : Z ⟶ fibrePower f n, g ≫ toBase f n = b ∧ ∀ a, g ≫ member f n a = x a := by
  obtain ⟨g, ⟨hg, hga⟩, hgu⟩ := existsUnique_points f n (Prestack.Hom.points b)
    (fun a ↦ Prestack.Hom.points (x a)) fun a ↦ congrArg (fun m ↦ Prestack.Hom.points m) (hx a)
  refine ⟨ObjectProperty.homMk (Over.homMk g ?_), ⟨?_, fun a ↦ ?_⟩, fun g' hg' ↦ ?_⟩
  · exact (congrArg (g ≫ ·) (Prestack.Hom.points_proj (toBase f n)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.proj) hg).trans
        (Prestack.Hom.points_proj b)))
  · ext1; ext1
    exact hg
  · ext1; ext1
    exact hga a
  · ext1; ext1
    exact hgu _ ⟨congrArg (fun m ↦ Prestack.Hom.points m) hg'.1,
      fun a ↦ congrArg (fun m ↦ Prestack.Hom.points m) (hg'.2 a)⟩

/-- **The universal property.** A map to a fibre power is a map `b` to the base with maps `x a` to
the source and paths from `b` to their images. -/
theorem existsUnique_hom (b : Z ⟶ Y) (x : Fin (n.len + 1) → (Z ⟶ X))
    (G : Fin (n.len + 1) → (Z.points ⊗ Δ[1] ⟶ Y.points))
    (hG : ∀ a, G a ≫ Y.proj = CartesianMonoidalCategory.fst _ _ ≫ Z.proj)
    (h₀ : ∀ a, ι₀ ≫ G a = Prestack.Hom.points b)
    (h₁ : ∀ a, ι₁ ≫ G a = Prestack.Hom.points (x a ≫ f)) :
    ∃! g : Z ⟶ fibrePower f n, g ≫ toBase f n = b ∧ ∀ a, g ≫ memberPoint f n a = x a ∧
      Prestack.Hom.points g ▷ Δ[1] ≫ memberPath f n a = G a := by
  choose y hy hu using fun a ↦ Prestack.fibreProduct.existsUnique_hom (𝟙 Y) f b (x a) (G a) (hG a)
    ((h₀ a).trans (congrArg (fun m ↦ Prestack.Hom.points m) (Category.comp_id b).symm)) (h₁ a)
  have hp (z : Z ⟶ Prestack.pathReplacement f) :
      z ≫ Prestack.pathReplacement.proj f = z ≫ Prestack.fibreProduct.fst (𝟙 Y) f := rfl
  obtain ⟨g, ⟨hg, hga⟩, hgu⟩ := existsUnique_lift f n b y fun a ↦ (hp _).trans (hy a).1
  refine ⟨g, ⟨hg, fun a ↦ ?_⟩, fun g' ⟨hg', hga'⟩ ↦ hgu g' ⟨hg', fun a ↦ hu a _ ⟨?_, ?_, ?_⟩⟩⟩
  · exact ⟨(congrArg (· ≫ Prestack.fibreProduct.snd (𝟙 Y) f) (hga a)).trans (hy a).2.1,
      (congrArg (Prestack.Hom.points · ▷ Δ[1] ≫ _) (hga a)).trans (hy a).2.2⟩
  · rw [← hp, Category.assoc, member_proj, hg']
  · exact (hga' a).1
  · exact (hga' a).2

variable {n}

/-- Maps to a fibre power with the same members and the same map to the base are equal. -/
theorem hom_ext {g h : Z ⟶ fibrePower f n} (hb : g ≫ toBase f n = h ≫ toBase f n)
    (hm : ∀ a, g ≫ member f n a = h ≫ member f n a) : g = h :=
  (existsUnique_lift f n _ _ fun a ↦ by rw [Category.assoc, member_proj]).unique ⟨hb, hm⟩
    ⟨rfl, fun _ ↦ rfl⟩

/-- Forgetting the last member of a tuple and keeping it make a fibre power the strict fibre product
with the path replacement. -/
theorem isPullback_last (n : ℕ) :
    IsPullback (Prestack.Hom.points (member f ⦋n + 1⦌ (Fin.last (n + 1))))
      (Prestack.Hom.points ((cechNerve f).δ (Fin.last (n + 1))))
      (Prestack.Hom.points (Prestack.pathReplacement.proj f))
      (Prestack.Hom.points (toBase f ⦋n⦌)) := by
  have hm {n : SimplexCategory} (a : Fin (n.len + 1)) : Prestack.Hom.points (member f n a) ≫
      Prestack.Hom.points (Prestack.pathReplacement.proj f) = Prestack.Hom.points (toBase f n) :=
    congrArg (fun m ↦ Prestack.Hom.points m) (member_proj f a)
  let d : (fibrePower f ⦋n + 1⦌).points ⟶ (fibrePower f ⦋n⦌).points :=
    Prestack.Hom.points ((cechNerve f).δ (Fin.last (n + 1)))
  have hd : d ≫ Prestack.Hom.points (toBase f ⦋n⦌) = Prestack.Hom.points (toBase f ⦋n + 1⦌) := rfl
  have hda (a : Fin (n + 1)) : d ≫ Prestack.Hom.points (member f ⦋n⦌ a) =
      Prestack.Hom.points (member f ⦋n + 1⦌ a.castSucc) := by
    rw [← Fin.succAbove_last_apply]
    rfl
  refine IsPullback.mk' (snd := d) ((hm _).trans hd.symm) (fun T a b h₁ h₂ ↦ ?_) fun T a b w ↦ ?_
  · refine (existsUnique_points f ⦋n + 1⦌ (b ≫ Prestack.Hom.points (toBase f ⦋n + 1⦌))
      (fun i ↦ b ≫ Prestack.Hom.points (member f ⦋n + 1⦌ i)) fun i ↦ by
        rw [Category.assoc, hm]).unique ⟨?_, fun i : Fin (n + 2) ↦ ?_⟩ ⟨rfl, fun _ ↦ rfl⟩
    · rw [← hd, reassoc_of% h₂]
    · refine Fin.lastCases h₁ (fun j ↦ ?_) i
      rw [← hda, reassoc_of% h₂]
  · obtain ⟨g, ⟨hg, hga⟩, -⟩ := existsUnique_points f ⦋n + 1⦌
      (b ≫ Prestack.Hom.points (toBase f ⦋n⦌))
      (Fin.lastCases (n := n + 1) a fun j ↦ b ≫ Prestack.Hom.points (member f ⦋n⦌ j))
      (Fin.lastCases (n := n + 1) (by rwa [Fin.lastCases_last]) fun j ↦ by
        rw [Fin.lastCases_castSucc, Category.assoc, hm])
    refine ⟨g, (hga (Fin.last (n + 1))).trans (Fin.lastCases_last ..), ?_⟩
    refine (existsUnique_points f ⦋n⦌ (b ≫ Prestack.Hom.points (toBase f ⦋n⦌))
      (fun i ↦ b ≫ Prestack.Hom.points (member f ⦋n⦌ i)) fun i ↦ by
        rw [Category.assoc, hm]).unique ⟨?_, fun i ↦ ?_⟩ ⟨rfl, fun _ ↦ rfl⟩
    · rw [Category.assoc, hd, hg]
    · rw [Category.assoc, hda]
      exact (hga _).trans (Fin.lastCases_castSucc ..)

/-- One more factor is the fibre product with `f`, and its first projection is the last face. -/
theorem exists_iso_fibreProduct (n : ℕ) :
    ∃ e : fibrePower f ⦋n + 1⦌ ≅ Prestack.fibreProduct (toBase f ⦋n⦌) f,
      e.hom ≫ Prestack.fibreProduct.fst _ _ = (cechNerve f).δ (Fin.last (n + 1)) ∧
      e.hom ≫ Prestack.fibreProduct.snd _ _ = memberPoint f ⦋n + 1⦌ (Fin.last (n + 1)) := by
  have h := InfinityCat.pathFibreProduct.isPullback_mapFirst (toBase f ⦋n⦌).hom f.hom
  let i := (isPullback_last f n).isoIsPullback _ _ h
  have h₁ : i.hom ≫ _ = _ := (isPullback_last f n).isoIsPullback_hom_fst _ _ h
  have h₂ : i.hom ≫ _ = _ := (isPullback_last f n).isoIsPullback_hom_snd _ _ h
  refine ⟨ObjectProperty.isoMk _ (Over.isoMk i ?_), ?_, ?_⟩
  · exact (congrArg (i.hom ≫ ·)
      (Over.w (Prestack.fibreProduct.fst (toBase f ⦋n⦌) f).hom).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fibrePower f ⦋n⦌).proj) h₂).trans
        (Over.w ((cechNerve f).δ (Fin.last (n + 1))).hom)))
  · ext1; ext1
    exact h₂
  · ext1; ext1
    exact (congrArg (fun m ↦ i.hom ≫ m.left)
      (InfinityCat.pathFibreProduct.mapFirst_snd (toBase f ⦋n⦌).hom f.hom)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁))

/-- The first fibre power is the path replacement of `f`. -/
theorem isIso_member_zero : IsIso (member f ⦋0⦌ (0 : Fin 1)) := by
  obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_lift f ⦋0⦌ (Prestack.pathReplacement.proj f)
    (fun _ ↦ 𝟙 _) fun _ ↦ Category.id_comp _
  refine ⟨g, hom_ext f ?_ fun a ↦ ?_, hg _⟩
  · rw [← member_proj f (0 : Fin 1), Category.assoc, ← Category.assoc g, hg, Category.id_comp]
    exact (Category.id_comp _).symm
  · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- The points of the first fibre power are those of the path replacement of `f`. -/
theorem isIso_points_member_zero : IsIso (Prestack.Hom.points (member f ⦋0⦌ (0 : Fin 1))) :=
  have := isIso_member_zero f
  inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (member f ⦋0⦌ (0 : Fin 1))))

/-- The map of the first fibre power to `X`. -/
noncomputable def toSource : fibrePower f ⦋0⦌ ⟶ X :=
  memberPoint f ⦋0⦌ (0 : Fin 1)

/-- **Level zero** of the Čech nerve is `X`. -/
theorem trivialFibrations_toSource : trivialFibrations (Prestack.Hom.points (toSource f)) :=
  have := isIso_points_member_zero f
  trivialFibrations_comp (trivialFibrations_of_isIso _)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom Y.property)

/-- **Level one** of the Čech nerve is `X ×_Y X`, and its faces are the two projections. -/
theorem exists_equivalence_fibreProduct :
    ∃ e : Prestack.fibreProduct f f ⟶ cechNerve f _⦋1⦌,
      e ≫ (cechNerve f).δ (0 : Fin 2) ≫ toSource f = Prestack.fibreProduct.fst f f ∧
      e ≫ (cechNerve f).δ (1 : Fin 2) ≫ toSource f = Prestack.fibreProduct.snd f f ∧
      InfinityCat.IsEquivalenceOver (Prestack.fibreProduct f f).proj (cechNerve f _⦋1⦌).proj
        (Prestack.Hom.points e) := by
  have := animatedAlgebras.quasicategory k
  let p := InfinityCat.pathFibreProduct.fst (𝟙 Y.obj) f.hom
  let s := InfinityCat.pathFibreProduct.snd (𝟙 Y.obj) f.hom
  have := isIso_points_member_zero f
  let m := asIso (Prestack.Hom.points (member f ⦋0⦌ (0 : Fin 1)))
  have hF : IsPullback (Prestack.Hom.points (member f ⦋1⦌ (1 : Fin 2)))
      (Prestack.Hom.points (member f ⦋1⦌ (0 : Fin 2))) p.left p.left :=
    (isPullback_last f 0).of_iso (Iso.refl _) (Iso.refl _) m (Iso.refl _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Eq.trans rfl (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (congrArg (fun m ↦ Prestack.Hom.points m)
        (member_proj f (n := ⦋0⦌) (0 : Fin 1)).symm))
  have hS := InfinityCat.pathFibreProduct.isPullback_mapFirst p f.hom
  let i := hS.isoIsPullback _ _ hF
  have h₁ : i.hom ≫ Prestack.Hom.points (member f ⦋1⦌ (1 : Fin 2)) = _ :=
    hS.isoIsPullback_hom_fst _ _ hF
  have h₂ : i.hom ≫ Prestack.Hom.points (member f ⦋1⦌ (0 : Fin 2)) = _ :=
    hS.isoIsPullback_hom_snd _ _ hF
  let I : InfinityCat.pathFibreProduct p f.hom ≅ (cechNerve f _⦋1⦌).obj := Over.isoMk i
    ((congrArg (i.hom ≫ ·) (Prestack.Hom.points_proj (member f ⦋1⦌ (0 : Fin 2))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
        (Over.w (InfinityCat.pathFibreProduct.fst p f.hom)))))
  let e := InfinityCat.pathFibreProduct.lift (InfinityCat.pathFibreProduct.mapFirst f.hom f.hom)
    (InfinityCat.pathFibreProduct.fst f.hom f.hom)
    (InfinityCat.pathFibreProduct.mapFirst_fst f.hom f.hom)
  have he := InfinityCat.pathFibreProduct.lift_projections
    (InfinityCat.pathFibreProduct.mapFirst f.hom f.hom)
    (InfinityCat.pathFibreProduct.fst f.hom f.hom)
    (InfinityCat.pathFibreProduct.mapFirst_fst f.hom f.hom)
  have hp := (Prestack.fibreProduct (Prestack.pathReplacement.proj f) f).property
  have hE := InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres
    (Prestack.fibreProduct f f).property hp e
    (InfinityCat.pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom f.hom X.property
      Y.property)
  refine ⟨ObjectProperty.homMk (e ≫ I.hom), ?_, ?_, hE.trans (Prestack.fibreProduct f f).property
    (cechNerve f _⦋1⦌).property
    (InfinityCat.isEquivalenceOver_of_overIso hp (cechNerve f _⦋1⦌).property I)⟩
  · ext1; ext1
    refine (Category.assoc _ _ _).trans ((congrArg (e.left ≫ ·) (Eq.trans ?_ (congrArg
      CommaMorphism.left (InfinityCat.pathFibreProduct.mapFirst_snd p f.hom)))).trans he.2.1)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.left) h₁)
  · ext1; ext1
    refine (Category.assoc _ _ _).trans ((congrArg (e.left ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ s.left) h₂))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he.1).trans
      (congrArg CommaMorphism.left (InfinityCat.pathFibreProduct.mapFirst_snd f.hom f.hom)))

end FibrePower

section CechNerve

variable (f : X ⟶ Y)

/-- A face of the Čech nerve forgets a member of a tuple. -/
theorem δ_member (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 1)) :
    (cechNerve f).δ i ≫ member f ⦋n⦌ a = member f ⦋n + 1⦌ (i.succAbove a) :=
  rfl

/-- A degeneracy of the Čech nerve repeats a member of a tuple. -/
theorem σ_member (n : ℕ) (i : Fin (n + 1)) (a : Fin (n + 2)) :
    (cechNerve f).σ i ≫ member f ⦋n + 1⦌ a = member f ⦋n⦌ (i.predAbove a) :=
  rfl

/-- A member of a tuple, as a map of the Čech nerve. -/
noncomputable def vertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    fibrePower f n ⟶ fibrePower f ⦋0⦌ :=
  (cechNerve f).map (SimplexCategory.const ⦋0⦌ n i).op

/-- **A groupoid object.** If two faces of a simplex cover it and meet in one vertex, the tuples
indexed by the simplex are the pairs of tuples indexed by the two faces that agree there. -/
theorem isPullback_of_cover {n a b : SimplexCategory} (s : a ⟶ n) (t : b ⟶ n) [Mono s] [Mono t]
    (i : Fin (a.len + 1)) (j : Fin (b.len + 1))
    (hst : ∀ x y, s.toOrderHom x = t.toOrderHom y ↔ x = i ∧ y = j)
    (hc : ∀ c, c ∈ Set.range s.toOrderHom ∨ c ∈ Set.range t.toOrderHom) :
    IsPullback ((cechNerve f).map s.op) ((cechNerve f).map t.op) (vertex f i) (vertex f j) := by
  have hs := SimplexCategory.mono_iff_injective.1 ‹Mono s›
  have ht := SimplexCategory.mono_iff_injective.1 ‹Mono t›
  refine IsPullback.mk' ?_ (fun Z g h h₁ h₂ ↦ ?_) fun Z g h w ↦ ?_
  · exact hom_ext f rfl fun _ ↦ congrArg (member f n) ((hst i j).2 ⟨rfl, rfl⟩)
  · refine hom_ext f (congrArg (· ≫ toBase f a) h₁) fun c ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hc c
    · exact congrArg (· ≫ member f a x) h₁
    · exact congrArg (· ≫ member f b x) h₂
  · have hij : g ≫ member f a i = h ≫ member f b j := congrArg (· ≫ member f ⦋0⦌ (0 : Fin 1)) w
    have hb : g ≫ toBase f a = h ≫ toBase f b := congrArg (· ≫ toBase f ⦋0⦌) w
    have hp {n : SimplexCategory} (g : Z ⟶ fibrePower f n) (a) :
        (g ≫ member f n a) ≫ Prestack.pathReplacement.proj f = g ≫ toBase f n := by
      rw [Category.assoc, member_proj]
    have (c : Fin (n.len + 1)) : ∃ m : Z ⟶ Prestack.pathReplacement f,
        m ≫ Prestack.pathReplacement.proj f = g ≫ toBase f a ∧
        (∀ x, s.toOrderHom x = c → m = g ≫ member f a x) ∧
        (∀ x, t.toOrderHom x = c → m = h ≫ member f b x) := by
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hc c
      · refine ⟨g ≫ member f a x, hp g x, fun y hy ↦ by rw [hs hy], fun y hy ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := (hst x y).1 hy.symm
        exact hij
      · refine ⟨h ≫ member f b x, (hp h x).trans hb.symm, fun y hy ↦ ?_, fun y hy ↦ by rw [ht hy]⟩
        obtain ⟨rfl, rfl⟩ := (hst y x).1 hy
        exact hij.symm
    choose m hm hms hmt using this
    obtain ⟨r, ⟨hr, hrm⟩, -⟩ := existsUnique_lift f n _ m hm
    exact ⟨r, hom_ext f hr fun c ↦ (hrm _).trans (hms _ c rfl),
      hom_ext f (hr.trans hb) fun c ↦ (hrm _).trans (hmt _ c rfl)⟩

/-- The maps of the Čech nerve to level zero are left fibrations, so that strict fibre products
over it are fibre products of prestacks. -/
theorem leftFibrations_vertex {n : SimplexCategory} (i : Fin (n.len + 1)) :
    leftFibrations (Prestack.Hom.points (vertex f i)) := by
  intro K L j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have := Prestack.leftFibrations_pathReplacement_proj f j hj
  have hm {n : SimplexCategory} (a : Fin (n.len + 1)) : Prestack.Hom.points (member f n a) ≫
      Prestack.Hom.points (Prestack.pathReplacement.proj f) = Prestack.Hom.points (toBase f n) :=
    congrArg (fun m ↦ Prestack.Hom.points m) (member_proj f a)
  have hv : Prestack.Hom.points (vertex f i) ≫ Prestack.Hom.points (toBase f ⦋0⦌) =
    Prestack.Hom.points (toBase f n) := rfl
  have hvi (a) : Prestack.Hom.points (vertex f i) ≫ Prestack.Hom.points (member f ⦋0⦌ a) =
    Prestack.Hom.points (member f n i) := rfl
  have (a : Fin (n.len + 1)) : ∃ l : L ⟶ (Prestack.pathReplacement f).points,
      j ≫ l = top ≫ Prestack.Hom.points (member f n a) ∧
      l ≫ Prestack.Hom.points (Prestack.pathReplacement.proj f) =
        bot ≫ Prestack.Hom.points (toBase f ⦋0⦌) ∧
      (a = i → ∀ o, l = bot ≫ Prestack.Hom.points (member f ⦋0⦌ o)) := by
    by_cases ha : a = i
    · subst ha
      refine ⟨bot ≫ Prestack.Hom.points (member f ⦋0⦌ (0 : Fin 1)), ?_, ?_, fun _ o ↦ ?_⟩
      · rw [← hvi (0 : Fin 1), reassoc_of% sq.w]
      · rw [Category.assoc, hm]
      · rw [Subsingleton.elim (α := Fin 1) o 0]
    · have sq' : CommSq (top ≫ Prestack.Hom.points (member f n a)) j
          (Prestack.Hom.points (Prestack.pathReplacement.proj f))
          (bot ≫ Prestack.Hom.points (toBase f ⦋0⦌)) :=
        ⟨by rw [Category.assoc, hm, ← hv, reassoc_of% sq.w]⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right, fun h ↦ (ha h).elim⟩
  choose l hl hlf hli using this
  obtain ⟨g, ⟨hg, hga⟩, -⟩ := existsUnique_points f n _ l hlf
  refine ⟨⟨⟨g, (existsUnique_points f n (top ≫ Prestack.Hom.points (toBase f n))
    (fun a ↦ top ≫ Prestack.Hom.points (member f n a)) fun a ↦ ?_).unique ⟨?_, fun a ↦ ?_⟩
      ⟨rfl, fun _ ↦ rfl⟩, (existsUnique_points f ⦋0⦌ (bot ≫ Prestack.Hom.points (toBase f ⦋0⦌))
    (fun a ↦ bot ≫ Prestack.Hom.points (member f ⦋0⦌ a)) fun a ↦ ?_).unique ⟨?_, fun a ↦ ?_⟩
      ⟨rfl, fun _ ↦ rfl⟩⟩⟩⟩
  · rw [Category.assoc, hm]
  · rw [Category.assoc, hg, ← hv, reassoc_of% sq.w]
  · rw [Category.assoc, hga, hl]
  · rw [Category.assoc, hm]
  · rw [Category.assoc, hv, hg]
  · rw [Category.assoc, hvi, hga, hli i rfl]

/-- The fibre powers are wide pullbacks of the path replacement. -/
noncomputable def isLimitCone (n : ℕ) : IsLimit (WidePullbackCone.mk (toBase f ⦋n⦌)
    (fun a : Fin (n + 1) ↦ member f ⦋n⦌ a) (fun a ↦ member_proj f (n := ⦋n⦌) a)) :=
  WidePullbackCone.IsLimit.mk _
    (fun t ↦ (existsUnique_lift f ⦋n⦌ t.base t.π t.condition).choose)
    (fun t ↦ (existsUnique_lift f ⦋n⦌ t.base t.π t.condition).choose_spec.1.1)
    (fun t a ↦ (existsUnique_lift f ⦋n⦌ t.base t.π t.condition).choose_spec.1.2 a)
    (fun t g h₁ h₂ ↦ (existsUnique_lift f ⦋n⦌ t.base t.π t.condition).choose_spec.2 g ⟨h₁, h₂⟩)

local instance (n : ℕ) : HasWidePullback Y (fun _ : Fin (n + 1) ↦ Prestack.pathReplacement f)
    fun _ ↦ Prestack.pathReplacement.proj f :=
  ⟨_, isLimitCone f n⟩

local instance (n : ℕ) : HasWidePullback (Arrow.mk (Prestack.pathReplacement.proj f)).right
    (fun _ : Fin (n + 1) ↦ (Arrow.mk (Prestack.pathReplacement.proj f)).left)
    fun _ ↦ (Arrow.mk (Prestack.pathReplacement.proj f)).hom :=
  ⟨_, isLimitCone f n⟩

/-- **Mathlib's Čech nerve**: the Čech nerve of `f` with its maps to `Y` is the one of Mathlib for
the path replacement of `f`. -/
theorem nonempty_iso_augmentedCechNerve : Nonempty (cechNerve.augmented f ≅
    (Arrow.mk (Prestack.pathReplacement.proj f)).augmentedCechNerve) := by
  let p := Arrow.mk (Prestack.pathReplacement.proj f)
  let e (n : SimplexCategoryᵒᵖ) : fibrePower f n.unop ≅ p.cechNerve.obj n :=
    (isLimitCone f n.unop.len).conePointUniqueUpToIso (limit.isLimit _)
  have hb (n) : (e n).hom ≫ WidePullback.base (fun _ : Fin (n.unop.len + 1) ↦ p.hom) =
      toBase f n.unop :=
    IsLimit.conePointUniqueUpToIso_hom_comp (isLimitCone f n.unop.len) (limit.isLimit _) none
  have hπ (n) (a) : (e n).hom ≫ WidePullback.π (fun _ : Fin (n.unop.len + 1) ↦ p.hom) a =
      member f n.unop a :=
    IsLimit.conePointUniqueUpToIso_hom_comp (isLimitCone f n.unop.len) (limit.isLimit _) (some a)
  refine ⟨Comma.isoMk (NatIso.ofComponents e fun {m n} θ ↦ ?_) (Iso.refl _) ?_⟩
  · have h₁ (a) : p.cechNerve.map θ ≫ WidePullback.π (fun _ : Fin (n.unop.len + 1) ↦ p.hom) a =
        WidePullback.π (fun _ : Fin (m.unop.len + 1) ↦ p.hom) (θ.unop.toOrderHom a) :=
      WidePullback.lift_π _ _ _ _ _
    have h₂ : p.cechNerve.map θ ≫ WidePullback.base (fun _ : Fin (n.unop.len + 1) ↦ p.hom) =
        WidePullback.base (fun _ : Fin (m.unop.len + 1) ↦ p.hom) :=
      WidePullback.lift_base _ _ _ _
    refine WidePullback.hom_ext (fun _ : Fin (n.unop.len + 1) ↦ p.hom) _ _ (fun a ↦ ?_) ?_
    · refine (Category.assoc _ _ _).trans ((congrArg ((cechNerve f).map θ ≫ ·) (hπ n a)).trans ?_)
      exact (hπ m (θ.unop.toOrderHom a)).symm.trans
        ((congrArg ((e m).hom ≫ ·) (h₁ a).symm).trans (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg ((cechNerve f).map θ ≫ ·) (hb n)).trans ?_)
      exact (hb m).symm.trans ((congrArg ((e m).hom ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)
  · refine NatTrans.ext (funext fun n ↦ ?_)
    exact (hb n).trans (Category.comp_id _).symm

/-- The fibre powers of `f` are the powers of `f` in the infinity-category of prestacks over `Y`. -/
theorem exists_isPowerFunctor :
    ∃ F : nerve FintypeCat.Skeleton.{u + 2}ᵒᵖ ⟶
        InfinityCat.altSliceOver (yonedaEquiv.symm (CoherentNerve.vertexOf Y)),
      InfinityCat.IsPowerFunctor (InfinityCat.altSliceOver.coneVertex _
        (CoherentNerve.morphismEdge f).edge (CoherentNerve.morphismEdge f).tgt_eq) F ∧
      F ≫ InfinityCat.altSliceOver.forget _ = CoherentNerve.nerveFunctor (fibrePowers f) := by
  obtain ⟨g, ⟨hg, hga⟩, -⟩ := existsUnique_lift f ⦋0⦌ f (fun _ ↦ Prestack.pathReplacement.incl f)
    fun _ ↦ (Prestack.PathReplacementSanity.incl_proj_snd f).1
  have hs : g ≫ toSource f = 𝟙 X :=
    (congrArg (· ≫ Prestack.fibreProduct.snd (𝟙 Y) f) (hga _)).trans
      (Prestack.PathReplacementSanity.incl_proj_snd f).2
  have (U V : Prestack k) : KanComplex (SimplicialCategory.sHom U V) :=
    kanComplex_overSHom U.obj V.obj V.property
  exact CoherentNerve.exists_isPowerFunctor_of_strictPowers (fibrePowers.toBase f)
    (fibrePowers.fibration_toBase f) (fibrePowers.existsUnique_sHom f)
    (Prestack.isInvertibleEdge_of_section (trivialFibrations_toSource f) hs) hg

/-- **The infinity-category of prestacks.** The simplicial prestack `cechNerve f` is a Čech nerve of
`f` in the infinity-category of prestacks. -/
theorem isCechNerve : InfinityCat.IsCechNerve (CoherentNerve.morphismEdge f)
    (CoherentNerve.nerveFunctor (AsSmall.down.{0, 0, u + 2} ⋙ cechNerve f)) := by
  obtain ⟨F, hF, h⟩ := exists_isPowerFunctor f
  refine ⟨F, hF, ?_⟩
  rw [InfinityCat.simplicialPower, Category.assoc, h]
  exact InfinityCat.areNaturallyEquivalent_refl _

open AugmentedSimplexCategory in
/-- With its maps to `Y` it is an augmented Čech nerve of `f` in the infinity-category of
prestacks. -/
theorem isAugmentedCechNerve : InfinityCat.IsAugmentedCechNerve (CoherentNerve.morphismEdge f)
    (CoherentNerve.nerveFunctor (AsSmall.down.{0, 0, u + 2} ⋙
      equivAugmentedSimplicialObject.inverse.obj (cechNerve.augmented f))) := by
  obtain ⟨F, hF, h⟩ := exists_isPowerFunctor f
  let B : AugmentedSimplexCategoryᵒᵖ ⥤ Prestack k :=
    InfinityCat.augmentedSimplexToFin.op ⋙ fibrePowers f
  let b : (fibrePowers f).obj (op (FintypeCat.Skeleton.mk 0)) ⟶ Y := (fibrePowers.toBase f).app _
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map b) := tuples.isIso_image_zero _
  have : IsIso b := isIso_of_reflects_iso b (ObjectProperty.ι _ ⋙ Over.forget _)
  let i := asIso b
  let e : equivAugmentedSimplicialObject.functor.obj B ≅ cechNerve.augmented f :=
    Comma.isoMk (Iso.refl _) i rfl
  let θ : B ≅ equivAugmentedSimplicialObject.inverse.obj (cechNerve.augmented f) :=
    equivAugmentedSimplicialObject.unitIso.app B ≪≫
      equivAugmentedSimplicialObject.inverse.mapIso e
  refine ⟨F, hF, ?_⟩
  rw [InfinityCat.augmentedSimplicialPower, Category.assoc, h]
  exact CoherentNerve.areNaturallyEquivalent_nerveFunctor
    (Functor.whiskerLeft AsSmall.down.{0, 0, u + 2} θ.hom) fun a ↦
      ⟨_, _, CoherentNerve.morphismEdge _, rfl,
        (InfinityCat.isInvertibleEdge_edgeMk_of_isIso (θ.hom.app (AsSmall.down.obj a))).map _⟩

/-- **Affine schemes.** The Čech nerve of a map of affine schemes consists of affine schemes: each
of its levels has an initial point, which lies over the algebra of functions. -/
theorem exists_isStronglyInitial_cechNerve {A B : (animatedAlgebras k) _⦋0⦌}
    (f : Prestack.Spec B ⟶ Prestack.Spec A) (n : ℕ) :
    ∃ t : (cechNerve f _⦋n⦌).points _⦋0⦌, InfinityCat.IsStronglyInitial t := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨p, hp⟩ := (InfinityCat.exists_isStronglyInitial_iff_of_trivialFibration
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom (Prestack.Spec A).property)).2
      ⟨_, PrestackSanity.isStronglyInitial_identityPoint B⟩
  induction n with
  | zero =>
    have := isIso_points_member_zero f
    exact (InfinityCat.exists_isStronglyInitial_iff_of_trivialFibration
      (trivialFibrations_of_isIso (Prestack.Hom.points (member f ⦋0⦌ (0 : Fin 1))))).2 ⟨p, hp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact InfinityCat.exists_isStronglyInitial_of_isPullback
      (InfinityCat.hasColimitsOfShape_iff_altSlice.1 FurtherNotions.hasPushouts_animatedAlgebras)
      (fibrePower f ⦋n⦌).property (Prestack.Spec A).property (Prestack.pathReplacement f).property
      (Prestack.Hom.points_proj (toBase f ⦋n⦌))
      (Prestack.Hom.points_proj (Prestack.pathReplacement.proj f))
      (Prestack.leftFibrations_pathReplacement_proj f) ht
      (PrestackSanity.isStronglyInitial_identityPoint A) hp (isPullback_last f n).flip

end CechNerve

section Augmentation

variable (f : X ⟶ Y)

/-- The augmentation is a map over animated algebras. -/
theorem augmentation_proj :
    cechNerve.augmentation f ≫ Y.proj = (Prestack.totalPoints (cechNerve f)).hom :=
  Over.w (Prestack.totalPoints.map (cechNerve.augmented f))

/-- On each level the map of an augmented simplicial prestack on the points of all levels is the
map of this level. -/
theorem relativeNerveOfValue_map (U : SimplicialObject.Augmented (Prestack k))
    (n : SimplexCategoryᵒᵖ) :
    Published2.relativeNerveOfValue _ (AsSmall.up.obj n) ≫ (Prestack.totalPoints.map U).left =
      Prestack.Hom.points (U.hom.app n) := by
  ext m p
  exact congrArg ((Prestack.Hom.points (U.hom.app n)).app m)
    (Functor.map_id_apply (U.left.obj n).points m p)

/-- On each level of the Čech nerve the augmentation is the map of the fibre power to `Y`. -/
theorem relativeNerveOfValue_augmentation (n : SimplexCategory) :
    Published2.relativeNerveOfValue _ (AsSmall.up.obj (op n)) ≫ cechNerve.augmentation f =
      Prestack.Hom.points (toBase f n) :=
  relativeNerveOfValue_map (cechNerve.augmented f) (op n)

/-- The augmentation determines the maps of prestacks from the levels to `Y`. -/
theorem map_eq_augmentation_iff (h : cechNerve f ⟶ (SimplicialObject.const _).obj Y) :
    (Prestack.totalPoints.map ⟨cechNerve f, Y, h⟩).left = cechNerve.augmentation f ↔
      h = (cechNerve.augmented f).hom := by
  refine ⟨fun H ↦ NatTrans.ext (funext fun n ↦ ?_), fun H ↦ by subst H; rfl⟩
  ext1; ext1
  exact (relativeNerveOfValue_map ⟨cechNerve f, Y, h⟩ n).symm.trans
    ((congrArg (_ ≫ ·) H).trans (relativeNerveOfValue_map (cechNerve.augmented f) n))

/-- The augmentation as a map over animated algebras, from the points of all levels. -/
noncomputable def augmentationOver :
    Prestack.totalPoints (cechNerve.augmented f).left ⟶ Y.obj :=
  Over.homMk (cechNerve.augmentation f) (augmentation_proj f)

/-- Two tuples over one point of `Y`, on any levels, are parts of one tuple.  So the source of the
augmentation is connected over each point of `Y`. -/
theorem exists_edge_edge_of_augmentation_eq
    {s t : (Prestack.totalPoints (cechNerve.augmented f).left).left _⦋0⦌}
    (h : (augmentationOver f).left.app _ s = (augmentationOver f).left.app _ t) :
    ∃ w, Nonempty (Edge w s) ∧ Nonempty (Edge w t) := by
  obtain ⟨⟨⟨m⟩⟩, p, rfl⟩ := Export.relativeNerve.exists_value_eq s
  obtain ⟨⟨⟨n⟩⟩, q, rfl⟩ := Export.relativeNerve.exists_value_eq t
  have haug (l : SimplexCategory) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (relativeNerveOfValue_augmentation f l) (op ⦋0⦌))
  obtain ⟨⟨y, x⟩, hx⟩ := p
  obtain ⟨⟨y', x'⟩, hx'⟩ := q
  obtain rfl : y = y' := (haug m ⟨(y, x), hx⟩).symm.trans (h.trans (haug n ⟨(y', x'), hx'⟩))
  have hl : m.len + 1 + (n.len + 1) = m.len + n.len + 1 + 1 := by omega
  have hw (a) : (Prestack.Hom.points (Prestack.pathReplacement.proj f)).app _
      (Fin.append x x' a) = y :=
    a.addCases (fun a ↦ (congrArg _ (Fin.append_left x x' a)).trans (hx a))
      fun a ↦ (congrArg _ (Fin.append_right x x' a)).trans (hx' a)
  let w : (fibrePower f ⦋m.len + n.len + 1⦌).points _⦋0⦌ :=
    ⟨(y, fun a ↦ Fin.append x x' (a.cast hl.symm)), fun a ↦ hw _⟩
  let F := AsSmall.down.{_, _, u + 1} ⋙ cechNerve f ⋙ ObjectProperty.ι _ ⋙ Over.forget _
  let i : m ⟶ ⦋m.len + n.len + 1⦌ :=
    SimplexCategory.mkHom ⟨fun a ↦ (a.castAdd (n.len + 1)).cast hl, fun _ _ h ↦ h⟩
  let j : n ⟶ ⦋m.len + n.len + 1⦌ := SimplexCategory.mkHom
    ⟨fun a ↦ (a.natAdd (m.len + 1)).cast hl, fun _ _ h ↦ Nat.add_le_add_left h _⟩
  obtain ⟨e⟩ := Export.relativeNerve.nonempty_edge_map (F := F) (AsSmall.up.map i.op) w
  obtain ⟨e'⟩ := Export.relativeNerve.nonempty_edge_map (F := F) (AsSmall.up.map j.op) w
  exact ⟨_, ⟨e.ofEq rfl (congrArg _ (Subtype.ext (Prod.ext rfl (funext (Fin.append_left x x')))))⟩,
    ⟨e'.ofEq rfl (congrArg _ (Subtype.ext (Prod.ext rfl (funext (Fin.append_right x x')))))⟩⟩

/-- The points of a prestack form an infinity-category. -/
theorem quasicategory_points (Y : Prestack k) : Quasicategory Y.points :=
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  quasicategory_of_innerFibration Y.proj

/-- The path of a point of the path replacement, as an edge from the image of its point of `X`. -/
theorem nonempty_edge_of_path (f : X ⟶ Y) (z : (Prestack.pathReplacement f).points _⦋0⦌) :
    Nonempty (Edge ((Prestack.Hom.points f).app _
      ((Prestack.Hom.points (Prestack.fibreProduct.snd (𝟙 Y) f)).app _ z))
        ((Prestack.Hom.points (Prestack.pathReplacement.proj f)).app _ z)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  obtain ⟨e, -⟩ := (leftFibrations.areNaturallyEquivalent_of_homotopy Y.property
    (InfinityCat.pathFibreProduct.homotopy (𝟙 Y : Y ⟶ Y).hom f.hom)
    (Prestack.fibreProduct.homotopy_proj _ _) (Prestack.PathReplacementSanity.homotopy_ends f).1
    (Prestack.PathReplacementSanity.homotopy_ends f).2).symm.exists_edge z
  exact ⟨e⟩

/-- An edge out of the image of a point `x` of `X` gives a path from its end to the image of a point
under `x`. -/
theorem exists_path_of_edge (f : X ⟶ Y) (x : X.points _⦋0⦌) {y : Y.points _⦋0⦌}
    (e : Edge ((Prestack.Hom.points f).app _ x) y) :
    ∃ z : (Prestack.pathReplacement f).points _⦋0⦌,
      (Prestack.Hom.points (Prestack.pathReplacement.proj f)).app _ z = y ∧
        Nonempty (Edge x ((Prestack.Hom.points (Prestack.fibreProduct.snd (𝟙 Y) f)).app _ z)) := by
  have h := Prestack.PathReplacementSanity.incl_proj_snd f
  obtain ⟨z, hz, ε, -⟩ := InfinityCat.LeftClass.exists_edge_from
    (Prestack.leftFibrations_pathReplacement_proj f)
    (t := (Prestack.Hom.points (Prestack.pathReplacement.incl f)).app _ x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun m ↦ Prestack.Hom.points m) h.1) (op ⦋0⦌)) x) e
  exact ⟨z, hz, ⟨(ε.map (Prestack.Hom.points (Prestack.fibreProduct.snd (𝟙 Y) f))).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun m ↦ Prestack.Hom.points m) h.2) (op ⦋0⦌)) x) rfl⟩⟩

/-- **The image of the augmentation** consists of the points of `Y` to which the image of a point of
`X` maps. -/
theorem range_augmentation :
    Set.range ((cechNerve.augmentation f).app (op ⦋0⦌)) =
      {y | ∃ x, Nonempty (Edge ((Prestack.Hom.points f).app _ x) y)} := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    let p := (show Export.RelativeNerveSimplex (strictFibrePower (Prestack.Hom.points
      (Prestack.pathReplacement.proj f))) ⦋0⦌ from s).family ⦋0⦌ (𝟙 _)
    obtain ⟨e⟩ := nonempty_edge_of_path f (p.1.2 0)
    exact ⟨_, ⟨e.ofEq rfl (p.2 0)⟩⟩
  · rintro ⟨x, ⟨e⟩⟩
    obtain ⟨z, hz, -⟩ := exists_path_of_edge f x e
    refine ⟨(Published2.relativeNerveOfValue _ (AsSmall.up.obj (op ⦋0⦌))).app _
      (⟨(y, fun _ ↦ z), fun _ ↦ hz⟩ : (fibrePower f ⦋0⦌).points _⦋0⦌), ?_⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (relativeNerveOfValue_augmentation f ⦋0⦌) (op ⦋0⦌)) _

/-- **The map from the geometric realisation.** The points of all levels have a universal map to a
prestack `R`, the geometric realisation of the Čech nerve, and the augmentation comes from a map of
prestacks `R ⟶ Y`. -/
theorem exists_isUniversalMapTo_comp_eq :
    ∃ (R : Prestack k) (p : Prestack.totalPoints (cechNerve f) ⟶ R.obj) (g : R ⟶ Y),
      IsUniversalMapTo ⊤ p ∧ p ≫ g.hom = augmentationOver f := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  have hf := Prestack.leftFibrations_pathReplacement_proj f
  let W := InfinityCat.fullSubcomplex Y.points
    (imageVertices (Prestack.Hom.points (Prestack.pathReplacement.proj f)))
  have hW := leftHornInclusions.rlp.comp_mem _ _
    (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ ↦ imageVertices_of_edge hf) Y.property
  let p : Prestack.totalPoints (cechNerve f) ⟶ InfinityCat.LeftLocalization.sub Y.proj W :=
    Over.homMk (Subcomplex.lift (strictCechNerve.augmentation _) (range_augmentation_le _))
      (augmentation_proj f)
  refine ⟨⟨InfinityCat.LeftLocalization.sub Y.proj W, hW⟩, p,
    ObjectProperty.homMk (InfinityCat.LeftLocalization.subι Y.proj W), ⟨hW, trivial, fun Z hZ _ ↦
      isLocalAlong_of_descends hZ p (descends_lift_augmentation hZ.isCoCartesianFibration hf
        (W.ι ≫ Y.proj))⟩, ?_⟩
  ext1
  exact Subcomplex.lift_ι _ (range_augmentation_le _)

/-- **Geometric realisation.** By the augmentation `Y` is the geometric realisation of the Čech
nerve of `f`, exactly when every point of `Y` comes from a point of `X`. -/
theorem isUniversalMapTo_augmentation_iff :
    IsUniversalMapTo ⊤ (Over.homMk (U := Prestack.totalPoints (cechNerve f)) (V := Y.obj)
      (cechNerve.augmentation f) (augmentation_proj f)) ↔
      ∀ y, ∃ x, Nonempty (Edge ((Prestack.Hom.points f).app _ x) y) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points Y
  have hP (y y' : Y.points _⦋0⦌) (e : Edge y y')
      (hy : ∃ x, Nonempty (Edge ((Prestack.Hom.points f).app _ x) y)) :
      ∃ x, Nonempty (Edge ((Prestack.Hom.points f).app _ x) y') := by
    obtain ⟨x, ⟨a⟩⟩ := hy
    exact ⟨x, ⟨(InfinityCat.exists_compStruct a e).choose⟩⟩
  refine ⟨fun h ↦ h.mem {y | ∃ x, Nonempty (Edge ((Prestack.Hom.points f).app _ x) y)}
    (fun z l hl ↦ ?_) (leftHornInclusions.rlp.comp_mem _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ hP) Y.property) trivial
    fun t ↦ (range_augmentation f).le ⟨t, rfl⟩, fun hf ↦ ⟨Y.property, trivial, fun Z hZ _ ↦ ?_⟩⟩
  · have h := leftFibrations.areNaturallyEquivalent_of_homotopy Y.property (snd Δ[0] _ ≫ l)
      (p := SSet.const z) (by rw [Category.assoc, hl, SSet.comp_const, SSet.comp_const]) rfl rfl
    obtain ⟨e, -⟩ := h.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨e', -⟩ := h.symm.exists_edge (stdSimplex.obj₀Equiv.symm 0)
    exact ⟨hP _ _ e, hP _ _ e'⟩
  · let W := InfinityCat.fullSubcomplex Y.points
      (imageVertices (Prestack.Hom.points (Prestack.pathReplacement.proj f)))
    let i := InfinityCat.LeftLocalization.subι Y.proj W
    have : IsIso ((Over.forget _).map i) :=
      (Subfunctor.eq_top_iff_isIso W).1 (top_le_iff.1 fun n y _ v ↦ by
        obtain ⟨x, ⟨e⟩⟩ := hf (Y.points.map v.op y)
        obtain ⟨z, hz, -⟩ := exists_path_of_edge f x e
        exact ⟨z, hz⟩)
    have := isIso_of_reflects_iso i (Over.forget _)
    exact cechNerve.isLocalAlong_augmentation f hZ (isLocalAlong_of_isIso hZ i)

/-- **Étale surjections.** If every point of `Y` comes from `X` étale locally, maps from `Y` to a
derived stack are maps from the geometric realisation of the Čech nerve
(Gaitsgory–Rozenblyum, volume 1, Lemma 2.3.8 on p.150). -/
theorem isLocalAlong_augmentation_of_etale [Algebra ℚ k]
    (hf : ∀ y, ∃ x y', Nonempty (Edge ((Prestack.Hom.points f).app _ x) y') ∧ ∃ e : Edge y y',
      animatedAlgebras.IsEtale (Y.proj.app _ e.edge) ∧
        animatedAlgebras.IsFaithfullyFlat (Y.proj.app _ e.edge))
    {Z : Over (animatedAlgebras k)} (hZ : IsDerivedStack Z) :
    IsLocalAlong (Over.homMk (U := Prestack.totalPoints (cechNerve f)) (V := Y.obj)
      (cechNerve.augmentation f) (augmentation_proj f)) Z := by
  refine cechNerve.isLocalAlong_augmentation f hZ.1 (isLocalAlong_fullSubcomplex_of_etale hZ
    Y.property (imageVertices_of_edge (Prestack.leftFibrations_pathReplacement_proj f)) fun y ↦ ?_)
  obtain ⟨x, y', ⟨g⟩, e, he⟩ := hf y
  obtain ⟨z, hz, -⟩ := exists_path_of_edge f x g
  exact ⟨y', ⟨z, hz⟩, e, he⟩

end Augmentation

section Classifying

variable (k : Type u) [CommRing k] (G : Type (u + 1)) [Group G]

/-- The classifying prestack of a group: the constant prestack on its classifying space. -/
noncomputable def classifying : Prestack k :=
  ⟨Over.mk (pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))),
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _
      (have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj G)
       InfinityFoundations.leftFibrations_toPoint _)⟩

/-- The base point of the classifying prestack. -/
noncomputable def basePoint : Prestack.point k ⟶ classifying k G :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _)
    (SSet.const (nerveEquiv.symm (SingleObj.star G))) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (pullback.lift_fst _ _ _))

/-- The projection of the classifying prestack to the classifying space. -/
noncomputable abbrev toSpace : (classifying k G).points ⟶ nerve (SingleObj G) :=
  pullback.snd _ _

/-- The classifying prestack is the geometric realisation of the Čech nerve of its base point. -/
theorem isUniversalMapTo_basePoint :
    IsUniversalMapTo ⊤ (Over.homMk (U := Prestack.totalPoints (cechNerve (basePoint k G)))
      (V := (classifying k G).obj) (cechNerve.augmentation (basePoint k G))
      (augmentation_proj _)) := by
  refine (isUniversalMapTo_augmentation_iff _).2 fun y ↦ ⟨(classifying k G).proj.app _ y, ?_⟩
  have h := (IsPullback.of_hasPullback (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
    (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))).map ((evaluation _ _).obj (op ⦋0⦌))
  refine ⟨(Edge.id y).ofEq (Types.ext_of_isPullback h ?_ ?_) rfl⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.Hom.points_proj (basePoint k G)) (op ⦋0⦌)) ((classifying k G).proj.app _ y)).symm
  · exact nerveEquiv.injective (Subsingleton.elim (α := SingleObj G) _ _)

variable {G}

/-- An element of the group as a loop at the base point. -/
noncomputable def loop (g : G) :
    (Prestack.point k).points ⊗ Δ[1] ⟶ (classifying k G).points :=
  pullback.lift (fst _ _) (snd _ _ ≫ yonedaEquiv.symm (nerve.edgeMk (C := SingleObj G)
    (x := SingleObj.star G) (y := SingleObj.star G) g).edge) (stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem loop_proj (g : G) : loop k g ≫ (classifying k G).proj = fst _ _ ≫ (Prestack.point k).proj :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _).symm

theorem ι₀_loop (g : G) : ι₀ ≫ loop k g = Prestack.Hom.points (basePoint k G) := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((ι₀_fst _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rw [InfinityCat.ι₀_snd_yonedaEquiv_symm]
    exact congrArg _ (Edge.src_eq _)

theorem ι₁_loop (g : G) : ι₁ ≫ loop k g = Prestack.Hom.points (basePoint k G) := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((ι₁_fst _).trans (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rw [InfinityCat.ι₁_snd_yonedaEquiv_symm]
    exact congrArg _ (Edge.tgt_eq _)

/-- The element of the group of an edge of its classifying space. -/
def element (e : (nerve (SingleObj G)) _⦋1⦌) : G :=
  ComposableArrows.hom e

theorem homEquiv_eq {x y : (nerve (SingleObj G)) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv e = element e.edge :=
  (nerve.homEquiv_apply (C := SingleObj G) (x := x) (y := y) e).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable {n : SimplexCategory}

/-- The paths of the members of a tuple, in the classifying space. -/
noncomputable def paths (a : Fin (n.len + 1)) :
    (fibrePower (basePoint k G) n).points ⊗ Δ[1] ⟶ nerve (SingleObj G) :=
  memberPath (basePoint k G) n a ≫ toSpace k G

/-- The element of the group of the path of a member of a tuple. -/
noncomputable def coordinate (p : (fibrePower (basePoint k G) n).points _⦋0⦌)
    (a : Fin (n.len + 1)) : G :=
  element (InfinityCat.homotopyEdge (paths k a) p).edge

/-- A family of elements of the group gives a tuple of copies of the base point over each
algebra. -/
theorem exists_coordinate_eq (g : Fin (n.len + 1) → G) :
    ∃ t : Prestack.point k ⟶ fibrePower (basePoint k G) n,
      ∀ A, coordinate k ((Prestack.Hom.points t).app _ A) = g := by
  obtain ⟨t, ⟨-, ht⟩, -⟩ := existsUnique_hom _ n (basePoint k G) (fun _ ↦ 𝟙 _)
    (fun a ↦ loop k (g a)) (fun a ↦ loop_proj k (g a)) (fun a ↦ ι₀_loop k (g a)) fun a ↦
      (ι₁_loop k (g a)).trans (congrArg (fun m ↦ Prestack.Hom.points m) (Category.id_comp _).symm)
  refine ⟨t, fun A ↦ funext fun a ↦ ?_⟩
  have hτ : Prestack.Hom.points t ▷ Δ[1] ≫ paths k a = loop k (g a) ≫ toSpace k G :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toSpace k G) (ht a).2)
  let z : ((Prestack.point k).points ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
    ((Prestack.point k).points.σ 0 A, SSet.yonedaEquiv (𝟙 Δ[1]))
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋1⦌)) z
  have h₂ : (loop k (g a) ≫ toSpace k G).app (op ⦋1⦌) z = ComposableArrows.mk₁
      (C := SingleObj G) (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (g a) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ _ : loop k (g a) ≫ toSpace k G = _) (op ⦋1⦌)) z).trans ?_
    let E : (Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj G) := SSet.yonedaEquiv.symm
      (nerve.edgeMk (C := SingleObj G) (x := SingleObj.star G) (y := SingleObj.star G) (g a)).edge
    exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) E).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp E)).trans (Equiv.apply_symm_apply _ _))
  refine Eq.trans (congrArg element (Eq.trans ?_ (h₁.trans h₂))) rfl
  refine congrArg ((paths k a).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact (σ_naturality_apply (Prestack.Hom.points t) 0 A).symm

/-- **The bar construction.** A map of tuples multiplies all coordinates by one element of the
group. -/
theorem exists_coordinate_mul_eq {p q : (fibrePower (basePoint k G) n).points _⦋0⦌} (e : Edge p q) :
    ∃ c : G, ∀ a, coordinate k q a * c = coordinate k p a := by
  have H₀ (a) : ι₀ ≫ paths k a =
      Prestack.Hom.points (toBase (basePoint k G) n) ≫ toSpace k G := by
    refine (ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toSpace k G)
        (Prestack.PathReplacementSanity.homotopy_ends (basePoint k G)).1))).trans ?_)
    exact congrArg (fun m ↦ Prestack.Hom.points m ≫ toSpace k G) (member_proj _ a)
  have H₁ (a) : ι₁ ≫ paths (n := n) k a = SSet.const (nerveEquiv.symm (SingleObj.star G)) := by
    refine (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toSpace k G)
        (Prestack.PathReplacementSanity.homotopy_ends (basePoint k G)).2))).trans ?_)
    refine (congrArg (Prestack.Hom.points (member (basePoint k G) n a) ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))).trans ?_
    exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
  refine ⟨element (e.map (Prestack.Hom.points (toBase (basePoint k G) n) ≫ toSpace k G)).edge,
    fun a ↦ ?_⟩
  have h₀ : element (e.map (ι₀ ≫ paths k a)).edge =
      element (e.map (Prestack.Hom.points (toBase (basePoint k G) n) ≫ toSpace k G)).edge :=
    congrArg (fun m : (fibrePower (basePoint k G) n).points ⟶ nerve (SingleObj G) ↦
      element (m.app _ e.edge)) (H₀ a)
  have h₁ : element (e.map (ι₁ ≫ paths k a)).edge = 1 :=
    (congrArg (fun m : (fibrePower (basePoint k G) n).points ⟶ nerve (SingleObj G) ↦
      element (m.app _ e.edge)) (H₁ a)).trans rfl
  rw [← h₀]
  exact (congrArg₂ (fun x y : G ↦ x * y) (homEquiv_eq _) (homEquiv_eq _)).symm.trans
    ((InfinityCat.homEquiv_map_comp_homotopyEdge (paths k a) e).trans
      ((congrArg₂ (fun x y : G ↦ x * y) ((homEquiv_eq _).trans h₁) (homEquiv_eq _)).trans
        (one_mul _)))

variable (G) in
/-- The fibre product of the point with itself over the classifying prestack of a nontrivial group
is not connected. -/
theorem exists_no_common_edge [Nontrivial G] :
    ∃ p q : (cechNerve (basePoint k G) _⦋1⦌).points _⦋0⦌,
      ∀ z, IsEmpty (Edge z p) ∨ IsEmpty (Edge z q) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨t, ht⟩ := exists_coordinate_eq k (n := ⦋1⦌) (1 : Fin 2 → G)
  obtain ⟨s, hs⟩ := exists_coordinate_eq k (n := ⦋1⦌) (![1, g] : Fin 2 → G)
  let A := animatedAlgebras.ofAlgebra (k := k) k
  refine ⟨(Prestack.Hom.points t).app _ A, (Prestack.Hom.points s).app _ A, fun z ↦ ?_⟩
  by_contra! h
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := h
  obtain ⟨c, hc⟩ := exists_coordinate_mul_eq k e
  obtain ⟨c', hc'⟩ := exists_coordinate_mul_eq k e'
  have key (a : Fin 2) : c = (![1, g] : Fin 2 → G) a * c' :=
    (one_mul c).symm.trans ((congrArg (· * c) (congrFun (ht A) a).symm).trans ((hc a).trans
      ((hc' a).symm.trans (congrArg (· * c') (congrFun (hs A) a)))))
  exact hg (mul_eq_right.1 ((key 1).symm.trans ((key 0).trans (one_mul c'))))

end Classifying

section Atlas

variable {ι : Type (u + 1)} (v : ι → Y.points _⦋0⦌)

/-- The affine of one of the points. -/
noncomputable def summand (i : ι) : Prestack.Spec (Y.proj.app _ (v i)) ⟶ atlasPoints v :=
  ObjectProperty.homMk (Over.homMk
    { app := fun _ ↦ ↾fun x ↦ ⟨i, x⟩
      naturality := fun _ _ _ ↦ rfl } rfl)

/-- **A coproduct.** A map out of the disjoint union is a family of maps out of the affines. -/
theorem existsUnique_desc (g : ∀ i, Prestack.Spec (Y.proj.app _ (v i)) ⟶ Z) :
    ∃! h : atlasPoints v ⟶ Z, ∀ i, summand v i ≫ h = g i := by
  refine ⟨Prestack.disjointUnion.desc g, fun i ↦ ?_, fun h hh ↦ ?_⟩
  · ext1; ext1; rfl
  · ext1; ext1; ext m ⟨i, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun g ↦ Prestack.Hom.points g) (hh i)) m) x

/-- The disjoint union is a coproduct in the infinity-category of prestacks, too: its inclusions are
the legs of a colimit cocone on the affines. -/
theorem exists_isColimitCocone [Nonempty ι] :
    ∃ h : (∐ fun _ : ULift.{u + 2} ι ↦ (Δ[0] : SSet.{u + 2})) ⊗ Δ[1] ⟶ prestacks k,
      InfinityCat.IsColimitCocone h (CoherentNerve.vertexOf (atlasPoints v)) ∧ ∀ i,
        Sigma.ι (fun _ : ULift.{u + 2} ι ↦ (Δ[0] : SSet.{u + 2})) i ▷ Δ[1] ≫ h =
          snd _ _ ≫ yonedaEquiv.symm (CoherentNerve.morphismEdge (summand v i.down)).edge := by
  have : Quasicategory (SimplicialNerve (Prestack k)) := LFib.quasicategory_nerve _
  refine CoherentNerve.exists_isColimitCocone_coproduct
    (fun j : ULift.{u + 2} ι ↦ summand v j.down) fun Z d ↦ ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun m ↦ funext fun θ ↦
      ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
    exact congrArg (fun s : (SimplicialCategory.sHom (Prestack.Spec (Y.proj.app _ (v t.1))) Z).obj d
      ↦ s.1.app m θ t.2) (congrFun h ⟨t.1⟩)
  · exact ⟨⟨{ app := fun m θ ↦ ↾fun t ↦ (x ⟨t.1⟩).1.app m θ t.2
              naturality := fun φ θ ↦ ConcreteCategory.hom_ext _ _ fun t ↦
                ConcreteCategory.congr_hom ((x ⟨t.1⟩).1.naturality φ θ) t.2 }, fun m θ ↦
      ConcreteCategory.hom_ext _ _ fun t ↦
        ConcreteCategory.congr_hom ((x ⟨t.1⟩).2 m θ) t.2⟩, rfl⟩

/-- The disjoint union has a point over an algebra `B` when there is a map to `B` from the algebra
of one of the points. -/
theorem exists_atlasPoint_over_iff (B : (animatedAlgebras k) _⦋0⦌) :
    (∃ x : (atlasPoints v).points _⦋0⦌, (atlasPoints v).proj.app _ x = B) ↔
      ∃ i, Nonempty (Edge (Y.proj.app _ (v i)) B) := by
  constructor
  · rintro ⟨⟨i, x⟩, hx⟩
    exact ⟨i, (PrestackSanity.exists_point_over_iff _ B).1 ⟨x, hx⟩⟩
  · rintro ⟨i, e⟩
    obtain ⟨x, hx⟩ := (PrestackSanity.exists_point_over_iff _ B).2 e
    exact ⟨⟨i, x⟩, hx⟩

/-- The map to `Y` takes the identity of the algebra of `v i` to `v i`. -/
theorem proj_identityPoint (i : ι) : (Prestack.Hom.points (summand v i ≫ atlasPoints.proj v)).app _
    (Prestack.Spec.identityPoint _) = v i :=
  (Prestack.exists_map_spec (v i)).choose_spec

/-- **The choice does not matter.** A map from the disjoint union that takes the identity of the
algebra of each `v i` to `v i` is equivalent to the chosen one. -/
theorem areNaturallyEquivalentOver_proj (g : atlasPoints v ⟶ Y) (hg : ∀ i,
      (Prestack.Hom.points (summand v i ≫ g)).app _ (Prestack.Spec.identityPoint _) = v i) :
    InfinityCat.AreNaturallyEquivalentOver Y.proj (Prestack.Hom.points g)
      (Prestack.Hom.points (atlasPoints.proj v)) := by
  have := animatedAlgebras.quasicategory k
  choose H h₀ h₁ hH using fun i ↦ Y.property.exists_homotopy_of_isStronglyInitial
    (PrestackSanity.isStronglyInitial_identityPoint (Y.proj.app _ (v i)))
    (Prestack.Hom.points (summand v i ≫ g)) (Prestack.Hom.points (summand v i ≫ atlasPoints.proj v))
    ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)
    ((hg i).trans (proj_identityPoint v i).symm)
  let e {m} (x : ((atlasPoints v).points ⊗ Δ[1] : SSet.{u + 1}).obj m) :
      ((Prestack.Spec (Y.proj.app _ (v x.1.1))).points ⊗ Δ[1] : SSet.{u + 1}).obj m := (x.1.2, x.2)
  let h : (atlasPoints v).points ⊗ Δ[1] ⟶ Y.points :=
    { app := fun m ↦ ↾fun x ↦ (H x.1.1).app m (e x)
      naturality := fun m m' φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact NatTrans.naturality_apply (H x.1.1) φ (e x) }
  refine areNaturallyEquivalentOver_of_overHomotopy (T := (atlasPoints v).obj) (Q := Y.obj)
    Y.property h ?_ ?_ ?_
  · ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₀ x.1) m) x.2
  · ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁ x.1) m) x.2
  · ext m x
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hH x.1.1) m) (e x)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj
      (summand v x.1.1 ≫ g)) m) x.1.2

/-- **The maps of an atlas.** If the points `v i` are given by maps `f i : Spec (A i) ⟶ Y`, the
affine of `v i` is `Spec (A i)`, and the map to `Y` is on it the map `f i`. -/
theorem exists_iso_spec (A : ι → (animatedAlgebras k) _⦋0⦌) (f : ∀ i, Prestack.Spec (A i) ⟶ Y)
    (hf : ∀ i, (Prestack.Hom.points (f i)).app _ (Prestack.Spec.identityPoint (A i)) = v i)
    (i : ι) :
    ∃ e : Prestack.Spec (A i) ≅ Prestack.Spec (Y.proj.app _ (v i)),
      InfinityCat.AreNaturallyEquivalentOver Y.proj
        (Prestack.Hom.points (e.hom ≫ summand v i ≫ atlasPoints.proj v))
        (Prestack.Hom.points (f i)) := by
  have := animatedAlgebras.quasicategory k
  have hA : A i = Y.proj.app _ (v i) := by
    rw [← hf i, PrestackSanity.map_point_over, PrestackSanity.proj_identityPoint]
  have key {C D : (animatedAlgebras k) _⦋0⦌} (h : C = D) :
      (Prestack.Hom.points (eqToHom (congrArg Prestack.Spec h))).app _
        (Prestack.Spec.identityPoint C) = Prestack.Spec.identityPoint D := by
    subst h
    rfl
  refine ⟨eqToIso (congrArg Prestack.Spec hA), ?_⟩
  obtain ⟨H, h₀, h₁, hH⟩ := Y.property.exists_homotopy_of_isStronglyInitial
    (PrestackSanity.isStronglyInitial_identityPoint (A i))
    (Prestack.Hom.points (eqToHom (congrArg Prestack.Spec hA) ≫ summand v i ≫ atlasPoints.proj v))
    (Prestack.Hom.points (f i))
    ((Prestack.Hom.points_proj _).trans (Prestack.Hom.points_proj _).symm)
    ((congrArg ((Prestack.Hom.points (summand v i ≫ atlasPoints.proj v)).app _) (key hA)).trans
      ((proj_identityPoint v i).trans (hf i).symm))
  exact areNaturallyEquivalentOver_of_overHomotopy (T := (Prestack.Spec (A i)).obj) (Q := Y.obj)
    Y.property H h₀ h₁ (hH.trans (congrArg (fst _ _ ≫ ·) (Prestack.Hom.points_proj _)))

/-- The disjoint union for a single point is the affine of the point. -/
theorem isIso_summand [Unique ι] : IsIso (summand v default) := by
  obtain ⟨g, hg, -⟩ := existsUnique_desc v fun i ↦
    eqToHom (congrArg (fun i ↦ Prestack.Spec (Y.proj.app _ (v i))) (Unique.eq_default i))
  refine ⟨g, hg default, ?_⟩
  refine (existsUnique_desc v (summand v)).unique (fun i ↦ ?_) fun _ ↦ Category.comp_id _
  obtain rfl := Unique.eq_default i
  rw [← Category.assoc, hg, eqToHom_refl, Category.id_comp]

/-- The affine of which of the points a point of their disjoint union lies in. -/
def index (x : (atlasPoints v).points _⦋0⦌) : ι :=
  x.1

/-- An edge of a disjoint union of simplicial sets lies in one of them. -/
theorem fst_eq_of_edge {F : ι → SSet.{u + 1}} {x x' : (familyUnion F) _⦋0⦌} (e : Edge x x') :
    x.1 = x'.1 := by
  have h₁ : ((familyUnion F).δ 1 e.edge).1 = e.edge.1 := rfl
  have h₀ : ((familyUnion F).δ 0 e.edge).1 = e.edge.1 := rfl
  rw [e.src_eq] at h₁
  rw [e.tgt_eq] at h₀
  exact h₁.trans h₀.symm

/-- The affines of the points are disjoint. -/
theorem index_eq_of_edge {x x' : (atlasPoints v).points _⦋0⦌} (e : Edge x x') :
    index v x = index v x' :=
  fst_eq_of_edge e

/-- Two copies of an affine are disjoint: some points of them have no common source. -/
theorem exists_no_common_edge_copies (y : Y.points _⦋0⦌) :
    ∃ x x' : (atlasPoints fun _ : ULift.{u + 1} Bool ↦ y).points _⦋0⦌,
      ∀ z, IsEmpty (Edge z x) ∨ IsEmpty (Edge z x') := by
  refine ⟨⟨⟨false⟩, Prestack.Spec.identityPoint _⟩, ⟨⟨true⟩, Prestack.Spec.identityPoint _⟩,
    fun z ↦ ?_⟩
  by_contra! h
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := h
  exact Bool.false_ne_true (congrArg ULift.down
    ((index_eq_of_edge _ e).symm.trans (index_eq_of_edge _ e')))

/-- One of two disjoint copies of an affine does not cover both: their union is not the geometric
realisation of its Čech nerve. -/
theorem not_isUniversalMapTo_copy (y : Y.points _⦋0⦌) :
    ¬ IsUniversalMapTo ⊤ (Over.homMk (U := Prestack.totalPoints (cechNerve
        (summand (fun _ : ULift.{u + 1} Bool ↦ y) ⟨true⟩))) (V := (atlasPoints _).obj)
      (cechNerve.augmentation (summand (fun _ : ULift.{u + 1} Bool ↦ y) ⟨true⟩))
      (augmentation_proj _)) := fun h ↦ by
  obtain ⟨x, ⟨e⟩⟩ := (isUniversalMapTo_augmentation_iff _).1 h
    ⟨⟨false⟩, Prestack.Spec.identityPoint _⟩
  exact Bool.false_ne_true (congrArg ULift.down (index_eq_of_edge _ e).symm)

/-- There is a map from `v i` to `y` exactly when a point of the affine of `v i` has a path from `y`
to its image. -/
theorem nonempty_edge_iff (i : ι) (y : Y.points _⦋0⦌) :
    (∃ z : (Prestack.pathReplacement (atlasPoints.proj v)).points _⦋0⦌,
      (Prestack.Hom.points (Prestack.pathReplacement.proj (atlasPoints.proj v))).app _ z = y ∧
        index v ((Prestack.Hom.points
          (Prestack.fibreProduct.snd (𝟙 Y) (atlasPoints.proj v))).app _ z) = i) ↔
      Nonempty (Edge (v i) y) := by
  have := quasicategory_points Y
  constructor
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨e⟩ := nonempty_edge_of_path (atlasPoints.proj v) z
    have key (x : (atlasPoints v).points _⦋0⦌) (hx : index v x = i) :
        Nonempty (Edge (v i) ((Prestack.Hom.points (atlasPoints.proj v)).app _ x)) := by
      obtain ⟨j, s⟩ := x
      obtain rfl : j = i := hx
      obtain ⟨a⟩ := (PrestackSanity.isStronglyInitial_identityPoint
        (Y.proj.app _ (v j))).nonempty_edge s
      exact ⟨(a.map (Prestack.Hom.points (Prestack.mapOfPoint (v j)))).ofEq
        (proj_identityPoint v j) rfl⟩
    obtain ⟨a⟩ := key _ hz
    exact ⟨(InfinityCat.exists_compStruct a e).choose⟩
  · rintro ⟨e⟩
    obtain ⟨z, hz, ⟨ε⟩⟩ := exists_path_of_edge (atlasPoints.proj v)
      (⟨i, Prestack.Spec.identityPoint _⟩ : (atlasPoints v).points _⦋0⦌)
      (e.ofEq (proj_identityPoint v i).symm rfl)
    exact ⟨z, hz, (index_eq_of_edge v ε).symm⟩

/-- **The fibre powers of an atlas.** Over a point `y` of `Y` there is a tuple with its members in
the affines of `v (i a)` exactly when all of these points map to `y`. -/
theorem exists_tuple_iff (n : SimplexCategory) (i : Fin (n.len + 1) → ι) (y : Y.points _⦋0⦌) :
    (∃ p : (fibrePower (atlasPoints.proj v) n).points _⦋0⦌,
      (Prestack.Hom.points (toBase (atlasPoints.proj v) n)).app _ p = y ∧
        ∀ a, index v ((Prestack.Hom.points (memberPoint (atlasPoints.proj v) n a)).app _ p) = i a) ↔
      ∀ a, Nonempty (Edge (v (i a)) y) := by
  constructor
  · rintro ⟨p, rfl, hp⟩ a
    exact (nonempty_edge_iff v (i a) _).1 ⟨_, p.2 a, hp a⟩
  · intro h
    choose z hz hi using fun a ↦ (nonempty_edge_iff v (i a) y).2 (h a)
    exact ⟨⟨(y, z), hz⟩, rfl, hi⟩

/-- **Surjectivity.** A family of points is jointly surjective exactly when the map from the
disjoint union of their affines is: every prime of a point of `Y` is reached by a point in the
image, which may also be taken in the image of a fibre power. -/
theorem isJointlySurjective_iff (n : SimplexCategory) :
    IsJointlySurjective (animatedAlgebras.piZero k) Y.proj v ↔
      ∀ (y : Y.points _⦋0⦌) (p : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj y)),
        ∃ (t : (fibrePower (atlasPoints.proj v) n).points _⦋0⦌)
          (e : Edge y ((Prestack.Hom.points (toBase (atlasPoints.proj v) n)).app _ t)),
          p ∈ Set.range (PrimeSpectrum.comap
            (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom) := by
  refine forall₂_congr fun y p ↦ ⟨fun ⟨i, z, e, g, h⟩ ↦ ?_, fun ⟨t, e, h⟩ ↦ ?_⟩
  · obtain ⟨t, rfl, -⟩ := (exists_tuple_iff v n (fun _ ↦ i) z).2 fun _ ↦ ⟨g⟩
    exact ⟨t, e, h⟩
  · obtain ⟨g⟩ := (exists_tuple_iff v n _ _).1 ⟨t, rfl, fun _ ↦ rfl⟩ 0
    exact ⟨_, _, e, g, h⟩

end Atlas

end DerivedGeometry.CechPrestackSanity
