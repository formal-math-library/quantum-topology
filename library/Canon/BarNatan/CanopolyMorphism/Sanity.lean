/-
Tests for morphisms from the canopoly of cobordisms to the canopoly of dotted cobordisms.
-/
import Canon.BarNatan.CanopolyMorphism
import Canon.Lemmas.BarNatan.CanopolyLaws
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.DottedPlanarUnique
import Canon.Lemmas.BarNatan.RegionExists
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Tests for morphisms from cobordisms to dotted cobordisms

Functors respect the operations of planar arc diagrams if and only if they respect them on the sets
of all morphisms.  Identities do so, and composites of functors that do so.

The operations on cobordisms and those on dotted cobordisms satisfy the laws of a planar algebra up
to natural isomorphism.

Regarding cobordisms as dotted cobordisms without dots is a morphism of canopolies.  With a sign for
the morphisms between a smoothing with closed curves and one without, it is still a functor for
every number of boundary points, but no longer a morphism of canopolies.
-/

namespace BarNatan.CanopolyMorphismSanity

open CategoryTheory FurtherNotions

universe v u v' u' v'' u''

/-! ### Functors that respect operations -/

section General

variable {C : ℕ → Type u} [∀ k, Category.{v} (C k)] {C' : ℕ → Type u'} [∀ k, Category.{v'} (C' k)]
  {C'' : ℕ → Type u''} [∀ k, Category.{v''} (C'' k)]
  {op : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
    PlanarArcDiagram (Fin d) ks k → (∀ i, C (ks i)) ⥤ C k}
  {op' : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
    PlanarArcDiagram (Fin d) ks k → (∀ i, C' (ks i)) ⥤ C' k}
  {op'' : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ},
    PlanarArcDiagram (Fin d) ks k → (∀ i, C'' (ks i)) ⥤ C'' k}

/-- **Functors respect the operations if and only if they respect those on the sets of all
morphisms**: the image of the morphism that a diagram `D` makes out of morphisms for its holes is
what `D` makes out of their images. -/
theorem respectsOperations_iff (F : ∀ k, C k ⥤ C' k) : RespectsOperations op op' F ↔
    ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k) {X Y : ∀ i, C (ks i)}
      (f : ∀ i, X i ⟶ Y i), Arrow.mk ((F k).map ((op D).map f)) =
        Arrow.mk ((op' D).map (X := fun i => (F (ks i)).obj (X i))
          (Y := fun i => (F (ks i)).obj (Y i)) fun i => (F (ks i)).map (f i)) :=
  ⟨fun h {_ _ _} D _ _ f => congrArg (fun G => Arrow.mk (G.map f)) (h D),
    fun h {_ _ _} D => Arrow.functor_ext fun _ _ f => h D f⟩

/-- The identity functors respect the operations. -/
theorem respectsOperations_id : RespectsOperations op op fun k => 𝟭 (C k) :=
  fun _ => rfl

/-- Composites of functors that respect the operations respect them. -/
theorem respectsOperations_comp {F : ∀ k, C k ⥤ C' k} {G : ∀ k, C' k ⥤ C'' k}
    (hF : RespectsOperations op op' F) (hG : RespectsOperations op' op'' G) :
    RespectsOperations op op'' fun k => F k ⋙ G k :=
  fun {_ ks k} D => (congrArg (· ⋙ G k) (hF D)).trans
    (congrArg (Functor.pi (fun i => F (ks i)) ⋙ ·) (hG D))

end General

/-! ### The canopolies of cobordisms and of dotted cobordisms -/

section Laws

open ComplementaryLemmas.PlanarMorphisms

variable {k : ℕ}

/-- The radial diagrams act as identities on the categories `Cob³/l`. -/
theorem nonempty_coblOp_radial_iso (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) :
    Nonempty (Functor.pi' (fun _ => 𝟭 (Cob3l k)) ⋙ D.toArcDiagram.coblOp D.planar ≅
      𝟭 (Cob3l k)) :=
  ⟨planarRadialNatIso D hD⟩

/-- The operations of planar arc diagrams on the categories `Cob³/l` are associative. -/
theorem nonempty_coblOp_subst_iso {d : ℕ} {ks : Fin d → ℕ} {D : PlanarArcDiagram (Fin d) ks k}
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} {E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)}
    {F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    (h : D.IsSubst E finSigmaFinEquiv F) :
    Nonempty (Functor.pi' (fun c => Pi.eval (fun i => ∀ j, Cob3l (ls i j))
          (finSigmaFinEquiv.symm c).1 ⋙ Pi.eval _ (finSigmaFinEquiv.symm c).2) ⋙
        F.toArcDiagram.coblOp F.planar ≅
      Functor.pi (fun i => (E i).toArcDiagram.coblOp (E i).planar) ⋙
        D.toArcDiagram.coblOp D.planar) := by
  obtain ⟨a, ha⟩ := exists_iso_subst h
  exact ⟨NatIso.ofComponents (fun X => renameLoops (a X)) fun f => ha f⟩

variable (R : Type) [CommRing R]

/-- The radial diagrams act as identities on the categories `Cob³•/l`. -/
theorem nonempty_dotlOp_radial_iso (D : PlanarArcDiagram (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = ArcDiagram.radial k) :
    Nonempty (Functor.pi' (fun _ => 𝟭 (Cob3Dotl R k)) ⋙ D.toArcDiagram.dotlOp D.planar ≅
      𝟭 (Cob3Dotl R k)) := by
  generalize D.planar = hp
  revert hp
  rw [hD]
  exact fun hp => ⟨NatIso.ofComponents
    (fun X => (ShiftedDotted.forget R k).mapIso (ShiftedDotted.isoOfIso R
      (ArcDiagram.radialIso (Cob3Dotl.smoothing R X)) (rfl : (0 : ℤ) = 0)))
    fun f => ArcDiagram.dotlMap_radial_comp R hp f⟩

/-- The operations of planar arc diagrams on the categories `Cob³•/l` are associative. -/
theorem nonempty_dotlOp_subst_iso {d : ℕ} {ks : Fin d → ℕ} {D : PlanarArcDiagram (Fin d) ks k}
    {e : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ} {E : ∀ i, PlanarArcDiagram (Fin (e i)) (ls i) (ks i)}
    {F : PlanarArcDiagram (Fin (∑ i, e i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k}
    (h : D.IsSubst E finSigmaFinEquiv F) :
    Nonempty (Functor.pi' (fun c => Pi.eval (fun i => ∀ j, Cob3Dotl R (ls i j))
          (finSigmaFinEquiv.symm c).1 ⋙ Pi.eval _ (finSigmaFinEquiv.symm c).2) ⋙
        F.toArcDiagram.dotlOp F.planar ≅
      Functor.pi (fun i => (E i).toArcDiagram.dotlOp (E i).planar) ⋙
        D.toArcDiagram.dotlOp D.planar) := by
  generalize F.planar = hp
  revert hp
  rw [h.toArcDiagram_eq]
  intro hp
  simp only [dotlOp_eq_dotCobLift]
  exact nonempty_iso_of_sigmaComp finSigmaFinEquiv
    (C := fun x : Σ i, Fin (e i) => Cob3Dotl R (ls x.1 x.2)) _ _ _
    (ArcDiagram.dotCobLiftSubstIso R D.toArcDiagram (fun i => (E i).toArcDiagram) D.planar
      (fun i => (E i).planar) finSigmaFinEquiv hp)

end Laws

/-! ### Morphisms from cobordisms to dotted cobordisms -/

/-- A morphism of canopolies sends the class of the cobordism that a diagram `D` glues from
cobordisms `c i` to what `D` makes out of the images of the classes of the `c i`. -/
theorem map_glued {R : Type} [CommRing R] {F : ∀ k, Cob3l k ⥤ Cob3Dotl R k}
    (hF : IsCanopolyMorphism F) {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) {O O' : ∀ i, Smoothing (ks i)}
    (c : ∀ i, Cobordism (O i) (O' i)) :
    Arrow.mk ((F k).map (Cob3l.homMk (D.toArcDiagram.map c))) =
      Arrow.mk ((D.toArcDiagram.dotlOp D.planar).map (X := fun i => (F (ks i)).obj (Cob3l.of (O i)))
        (Y := fun i => (F (ks i)).obj (Cob3l.of (O' i)))
          fun i => (F (ks i)).map (Cob3l.homMk (c i))) :=
  (congrArg (fun f => Arrow.mk ((F k).map f)) (D.toArcDiagram.coblOp_map D.planar c)).symm.trans
    ((respectsOperations_iff F).1 hF D fun i => Cob3l.homMk (c i))

/-- **Regarding cobordisms as dotted cobordisms without dots** is a morphism of canopolies. -/
theorem isCanopolyMorphism_toDotted (R : Type) [CommRing R] :
    IsCanopolyMorphism (Cob3l.toDotted R) := fun D =>
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (D.toArcDiagram.dotlMap_toDotted_map R D.planar f).symm

/-- A morphism of canopolies keeps every smoothing, as a smoothing is what one obtains from a planar
arc diagram without holes. -/
theorem obj_smoothing {R : Type} [CommRing R] {F : ∀ k, Cob3l k ⥤ Cob3Dotl R k}
    (hF : IsCanopolyMorphism F) {ks : Fin 0 → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin 0) ks k)
    (P : ∀ i, Smoothing (ks i)) :
    (F k).obj (Cob3l.of (D.toArcDiagram.smoothing P)) =
      Cob3Dotl.of R (D.toArcDiagram.smoothing P) :=
  (Functor.congr_obj (hF D) fun i => Cob3l.of (P i)).trans
    (congrArg (fun Q => Cob3Dotl.of R (D.toArcDiagram.smoothing Q)) (funext fun i => i.elim0))

/-! ### A sign that the operations do not respect -/

open scoped Classical in
/-- The sign `-1` for a smoothing with closed curves, and `1` for a smoothing without. -/
noncomputable def sign {k : ℕ} (X : Cob3l k) : ℤ := if Nonempty X.smoothing.Loop then -1 else 1

theorem sign_mul_self {k : ℕ} (X : Cob3l k) : sign X * sign X = 1 := by
  unfold sign
  split_ifs <;> rfl

/-- Regarding cobordisms as dotted cobordisms without dots, with the sign `-1` for the morphisms
between a smoothing with closed curves and one without. -/
noncomputable def signed (k : ℕ) : Cob3l k ⥤ Cob3Dotl ℤ k where
  obj := (Cob3l.toDotted ℤ k).obj
  map {X Y} f := (sign X * sign Y) • (Cob3l.toDotted ℤ k).map f
  map_id X := by rw [sign_mul_self, one_smul, CategoryTheory.Functor.map_id]
  map_comp {X Y Z} f g := by
    rw [Functor.map_comp, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
    congr 1
    linear_combination -(sign X * sign Z) * sign_mul_self Y

/-- The planar arc diagram with one hole and one closed curve, without marked points. -/
def beside : ArcDiagram (Fin 1) (fun _ => 0) 0 where
  pair := id
  pair_pair := fun _ => rfl
  pair_ne := by decide
  loops := 1

/-- **These functors are no morphism of canopolies**: the birth of a circle has the sign `-1`, but
beside a closed curve it has the sign `1`. -/
theorem not_isCanopolyMorphism_signed : ¬ IsCanopolyMorphism signed := by
  intro h
  have hB : beside.IsDrawable := by decide
  have hop : beside.coblOp hB ⋙ signed 0 = Functor.pi (fun _ => signed 0) ⋙ beside.dotlOp hB := by
    obtain ⟨D, hD⟩ := hB.exists_planarArcDiagram
    have hD' : D.toArcDiagram.coblOp D.planar ⋙ signed 0 =
        Functor.pi (fun _ => signed 0) ⋙ D.toArcDiagram.dotlOp D.planar := h D
    revert hD'
    generalize D.planar = hp
    revert hp
    rw [hD]
    exact fun _ hD' => hD'
  have hadd : IsSlotAdditive (beside.dotlOp (R := ℤ) hB) := fun _ _ f i g h =>
    beside.dotlMap_update_add ℤ hB f i g h
  -- the birth of a circle
  let X : Fin 1 → Cob3l 0 := fun _ => Cob3l.of (Smoothing.circles 0)
  let Y : Fin 1 → Cob3l 0 := fun _ => Cob3l.of (Smoothing.circles 1)
  let f : X ⟶ Y := fun _ => Cob3l.homMk (Cobordism.elementary 1 0)
  let g : ∀ i, Cob3Dotl.of ℤ (Smoothing.circles 0) ⟶ Cob3Dotl.of ℤ (Smoothing.circles 1) :=
    fun i : Fin 1 => (Cob3l.toDotted ℤ 0).map (f i)
  let w := (beside.dotlOp hB).map (X := fun _ => Cob3Dotl.of ℤ (Smoothing.circles 0))
    (Y := fun _ => Cob3Dotl.of ℤ (Smoothing.circles 1)) g
  have h1 : (sign ((beside.coblOp hB).obj X) * sign ((beside.coblOp hB).obj Y)) •
      (Cob3l.toDotted ℤ 0).map ((beside.coblOp hB).map f) = (∏ i, sign (X i) * sign (Y i)) • w :=
    (Functor.congr_hom hop f).trans (((Category.id_comp _).trans (Category.comp_id _)).trans
      (hadd.map_zsmul _ g))
  have hs : ∀ Z : Fin 1 → Cob3l 0, sign ((beside.coblOp hB).obj Z) = -1 :=
    fun Z => if_pos ⟨Sum.inl (0 : Fin 1)⟩
  have hX : sign (X 0) = 1 := if_neg fun ⟨l⟩ => Fin.elim0 l
  have hY : sign (Y 0) = -1 := if_pos ⟨(0 : Fin 1)⟩
  have hw : w = (Cob3l.toDotted ℤ 0).map ((beside.coblOp hB).map f) :=
    beside.dotlMap_toDotted_map ℤ hB f
  rw [hs, hs, Fin.prod_univ_one, hX, hY, ← hw] at h1
  -- the disk with a dot closes the circle again
  let v := (beside.dotlOp hB).map (X := fun _ => Cob3Dotl.of ℤ (Smoothing.circles 1))
    (Y := fun _ => Cob3Dotl.of ℤ (Smoothing.circles 0))
    fun _ => Cob3Dotl.homMk ℤ (DottedCobordism.cap 1)
  have hg : Cob3Dotl.homMk ℤ (DottedCobordism.cup 0) = g 0 := by
    refine Eq.trans ?_ (Cob3l.toDotted_map_homMk ℤ (Cobordism.elementary 1 0)).symm
    exact congrArg (Cob3Dotl.homMk ℤ) (by decide)
  have hwv : w ≫ v = 𝟙 _ := by
    refine ((beside.dotlOp hB).map_comp _ _).symm.trans (Eq.trans ?_ ((beside.dotlOp hB).map_id _))
    refine congrArg (beside.dotlOp hB).map (funext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    exact (congrArg (· ≫ _) hg.symm).trans (Cob3Dotl.homMk_cup_zero_comp_homMk_cap_one ℤ)
  have h2 : (2 : ℤ) • w = 0 := (sub_smul (-1 * -1) (1 * -1) w).trans (sub_eq_zero.2 h1)
  have h3 : (2 : ℤ) • (w ≫ v) = 0 :=
    (Preadditive.zsmul_comp _ _ _).symm.trans ((congrArg (· ≫ v) h2).trans Limits.zero_comp)
  exact absurd ((Cob3Dotl.zsmul_id_eq_zero_iff ℤ _ 2).1 (hwv ▸ h3)) (by decide)

end BarNatan.CanopolyMorphismSanity
