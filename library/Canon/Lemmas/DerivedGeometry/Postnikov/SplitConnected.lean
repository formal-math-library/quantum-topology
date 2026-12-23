import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres

/-!
# Images of fibres over split extensions and equivalences over animated algebras

Over the square of `T ⊕ N[m]` the fibre at the apex of a local left fibration is the space of
loops of the fibre at the base `T ⊕ N[m + 1]`.  So a map to it from a left fibration with
connected fibres over the cover has one component in its image at the apex as soon as the loops
at the image of a section are connected.  A map of left fibrations to which the comparison on
split extensions applies is an equivalence over animated algebras.

## Main results

* `SSet.IsLocalAlong.subsingleton_range_mapπ₀_apex`: one component in the image at the apex of a
  cospan square.
* `DerivedGeometry.subsingleton_range_mapπ₀_squareZeroShift`: the same over split extensions.
* `DerivedGeometry.isEquivalenceOver_of_splitExtensions`: the criterion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.mapOver HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace HigherCat

/-- Two points of a fibre product along a fibration with images in the same components are in one
component when the base has connected loops at their image. -/
theorem π₀_mk_eq_of_fibreProduct {T E₁ E₂ B : SSet.{u}} [SSet.KanComplex E₁] [SSet.KanComplex E₂]
    [SSet.KanComplex B] {a : T ⟶ E₁} {b : T ⟶ E₂} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} [Fibration p₁]
    (sq : IsPullback a b p₁ p₂) {v v' : T _⦋0⦌}
    (h₁ : SSet.π₀.mk (a.app _ v) = SSet.π₀.mk (a.app _ v'))
    (h₂ : SSet.π₀.mk (b.app _ v) = SSet.π₀.mk (b.app _ v'))
    (h : Subsingleton (SSet.π₀ (hoPullback ((SSet.const (a.app _ v') : Δ[0] ⟶ E₁) ≫ p₁)
      ((SSet.const (a.app _ v') : Δ[0] ⟶ E₁) ≫ p₁)))) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  let L := hoPullback.lift sq.w
  have ha : ∀ w, (hoPullback.fst p₁ p₂).app _ (L.app _ w) = a.app _ w := fun w => by
    exact congrArg (fun m => m.app (op ⦋0⦌) w) (hoPullback.lift_fst sq.w)
  have hb : ∀ w, (hoPullback.snd p₁ p₂).app _ (L.app _ w) = b.app _ w := fun w => by
    exact congrArg (fun m => m.app (op ⦋0⦌) w) (hoPullback.lift_snd sq.w)
  refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine π₀_mk_eq_of_legs p₁ p₂ ?_ ?_ ?_
  · rw [ha, ha, h₁]
  · rw [hb, hb, h₂]
  · rw [ha]
    exact h

end HigherCat

namespace InfinityCat.mapOver

variable {B : SSet.{u}} {W : Over B} (c : Over.mk (𝟙 B) ⟶ W)

/-- The values of a section, as a point of the maps over the base. -/
def sectionValues {S : SSet.{u}} (p : S ⟶ B) : Δ[0] ⟶ mapOver p W.hom :=
  curry p W.hom (fst _ _ ≫ p ≫ c.left) (by
    rw [Category.assoc, Category.assoc, Over.w c]
    exact congrArg (fst _ _ ≫ ·) (Category.comp_id _))

/-- The values of a section restrict to its values. -/
theorem sectionValues_precomp {S T : SSet.{u}} (i : S ⟶ T) {p : S ⟶ B} {π : T ⟶ B}
    (hi : i ≫ π = p) : sectionValues c π ≫ precomp i hi W.hom = sectionValues c p := by
  subst hi
  apply hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_precomp_ev,
    whisker_exchange_assoc, sectionValues, sectionValues, whiskerLeft_curry_ev,
    whiskerLeft_curry_ev, whiskerRight_fst_assoc, Category.assoc]

/-- The value of a section at a vertex. -/
theorem sectionValues_pointIso_fst (t : B _⦋0⦌) :
    (sectionValues c (SSet.const (X := Δ[0]) t) ≫ (pointIso W.hom t).hom) ≫ pullback.fst _ _ =
      SSet.const (c.left.app _ t) := by
  have h : sectionValues c (SSet.const (X := Δ[0]) t) ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
      lift (𝟙 _) (𝟙 _) ≫ Δ[0] ◁ sectionValues c (SSet.const (X := Δ[0]) t) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  simp only [pointIso, Category.assoc, pullback.lift_fst]
  rw [reassoc_of% h, sectionValues, whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp,
    SSet.const_comp]

end InfinityCat.mapOver

namespace SSet

variable {B : SSet.{u}} {W Y T' : Over B} {D : nerve (AsSmall.{u} WalkingCospan) ⟶ B}
  {j : Over.mk D ⟶ T'} {t' : T'.left _⦋0⦌}

/-- A map into a left fibration local along a cone on a cospan, from one with connected fibres
over the feet, has one component in its image over the apex when the loops over the end are
connected at the image of the value of a section. -/
theorem IsLocalAlong.subsingleton_range_mapπ₀_apex (hW : leftFibrations W.hom)
    (hY : leftFibrations Y.hom) (hj : IsLocalAlong j W)
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left))
    [Subsingleton (π₀ (pullback Y.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left))))))]
    [Subsingleton (π₀ (pullback Y.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right))))))]
    (q : Y ⟶ W) (c : Over.mk (𝟙 B) ⟶ Y)
    (h : ∀ w : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0])
        (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))),
      w ≫ pullback.fst _ _ = SSet.const
        ((c ≫ q).left.app _ (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) →
      Subsingleton (π₀ (HigherCat.hoPullback w w))) :
    (Set.range (mapπ₀ (overFibreMap q (T'.hom.app _ t')))).Subsingleton := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hY.kanComplex_mapOver g
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  have sq := isPullback_precomp_union W.hom D leftLeg_sup_rightLeg
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] :
      Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ leftLeg.ι ≫ D = _)
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] :
      Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _) ≫ rightLeg.ι ≫ D = _)
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj
  let b₀ := (leftLeg.{u} ⊓ rightLeg).ι ≫ D
  have hb : b₀.app _ vo =
      D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
    congrArg (fun x => D.app (op ⦋0⦌) x) hvo
  have hev := isWeakEquivalence_evalFibre b₀ W.hom hW vo ao
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have sw : ∀ {A A' A'' C : SSet.{u}} {f : A ⟶ A'} {g : A' ⟶ C} {f' : A ⟶ A''} {g' : A'' ⟶ C},
      f ≫ g = f' ≫ g' → ∀ v, mapπ₀ g (π₀.mk (f.app _ v)) = mapπ₀ g' (π₀.mk (f'.app _ v)) :=
    fun {A _ _ C _ _ _ _} h v => congrArg (fun m : A ⟶ C => mapπ₀ m (π₀.mk v)) h
  -- maps out of the legs into `Y` form connected spaces
  have hE₁ : Subsingleton (π₀ (mapOver (leftLeg.ι ≫ D) Y.hom)) := by
    have : Subsingleton (π₀ (pullback Y.hom
        (SSet.const (X := Δ[0]) ((leftLeg.ι ≫ D).app _ vl)))) := by
      change Subsingleton (π₀ (pullback Y.hom (SSet.const (D.app _ vl.1))))
      rw [hvl]; infer_instance
    exact (isWeakEquivalence_evalFibre _ Y.hom hY vl al).bijective_mapπ₀.1.subsingleton
  have hE₂ : Subsingleton (π₀ (mapOver (rightLeg.ι ≫ D) Y.hom)) := by
    have : Subsingleton (π₀ (pullback Y.hom
        (SSet.const (X := Δ[0]) ((rightLeg.ι ≫ D).app _ vr)))) := by
      change Subsingleton (π₀ (pullback Y.hom (SSet.const (D.app _ vr.1))))
      rw [hvr]; infer_instance
    exact (isWeakEquivalence_evalFibre _ Y.hom hY vr ar).bijective_mapπ₀.1.subsingleton
  have hs : ∀ w : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (b₀.app _ vo)),
      w ≫ pullback.fst _ _ = SSet.const ((c ≫ q).left.app _ (b₀.app _ vo)) →
      Subsingleton (π₀ (HigherCat.hoPullback w w)) := by
    rw [hb]; exact h
  -- the images of maps out of the cospan have one component
  have key : ∀ z z' : (mapOver D Y.hom) _⦋0⦌, π₀.mk ((postcomp D q.left (Over.w q)).app _ z) =
      π₀.mk ((postcomp D q.left (Over.w q)).app _ z') := fun z z' => by
    let P₁ := postcomp (leftLeg.ι ≫ D) q.left (Over.w q)
    let P₂ := postcomp (rightLeg.ι ≫ D) q.left (Over.w q)
    let rY := precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) Y.hom
    refine HigherCat.π₀_mk_eq_of_fibreProduct sq ?_ ?_ ?_
    · have e := sw (postcomp_precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) q.left (Over.w q))
      exact (e z).trans ((congrArg _ (Subsingleton.elim _ _)).trans (e z').symm)
    · have e := sw (postcomp_precomp rightLeg.ι (rfl : rightLeg.ι ≫ D = _) q.left (Over.w q))
      exact (e z).trans ((congrArg _ (Subsingleton.elim _ _)).trans (e z').symm)
    · let r := precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
        (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = b₀) W.hom
      let s₁ := sectionValues c (leftLeg.ι ≫ D) ≫ P₁
      have hs₁ : (s₁ ≫ r ≫ evalFibre b₀ W.hom vo) ≫ pullback.fst _ _ =
          SSet.const ((c ≫ q).left.app _ (b₀.app _ vo)) := by
        simp only [s₁, r, P₁, Category.assoc]
        rw [reassoc_of% postcomp_precomp, reassoc_of% sectionValues_precomp,
          reassoc_of% postcomp_evalFibre, pullback.lift_fst, evalFibre, Category.assoc,
          ← Category.assoc (sectionValues c b₀), sectionValues_precomp, ← Category.assoc,
          ← Category.assoc, Category.assoc _ _ (pullback.fst _ _)]
        rw [← Category.assoc, sectionValues_pointIso_fst, SSet.const_comp]
        rfl
      let e : Δ[0] ⟶ mapOver (leftLeg.ι ≫ D) W.hom := SSet.const
        ((precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) W.hom).app _
          ((postcomp D q.left (Over.w q)).app _ z'))
      have := kanComplex_fibre_of_leftFibration hW (b₀.app _ vo)
      have : Subsingleton (π₀ (HigherCat.hoPullback (e ≫ r ≫ evalFibre b₀ W.hom vo)
          (e ≫ r ≫ evalFibre b₀ W.hom vo))) := by
        refine HigherCat.subsingleton_π₀_loops_congr ?_ (hs _ hs₁)
        have hz : π₀.mk (yonedaEquiv s₁) = π₀.mk (yonedaEquiv e) := by
          rw [SSet.yonedaEquiv_const, yonedaEquiv_comp]
          exact (congrArg (mapπ₀ P₁) (Subsingleton.elim
            (π₀.mk (yonedaEquiv (sectionValues c (leftLeg.ι ≫ D)))) _)).trans
            (sw (postcomp_precomp leftLeg.ι (rfl : leftLeg.ι ≫ D = _) q.left (Over.w q)) z').symm
        rw [yonedaEquiv_comp, yonedaEquiv_comp e, ← mapπ₀_mk, ← mapπ₀_mk]
        exact congrArg _ hz
      exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hev
        ((Category.assoc e r _).trans (Category.id_comp _).symm)
        ((Category.assoc e r _).trans (Category.id_comp _).symm)).bijective_mapπ₀.1.subsingleton
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
  obtain ⟨m, rfl⟩ := (isWeakEquivalence_evalFibre T'.hom Y.hom hY t' ht').bijective_mapπ₀.2 x
  obtain ⟨m', rfl⟩ := (isWeakEquivalence_evalFibre T'.hom Y.hom hY t' ht').bijective_mapπ₀.2 x'
  obtain ⟨m, rfl⟩ := π₀.mk_surjective m
  obtain ⟨m', rfl⟩ := π₀.mk_surjective m'
  have e := sw (postcomp_evalFibre T'.hom Y.hom t' q.left (Over.w q))
  rw [mapπ₀_mk, mapπ₀_mk]
  refine ((e m).symm.trans (congrArg _ (hj.bijective_mapπ₀.1 ?_))).trans (e m')
  rw [sw (postcomp_precomp j.left (Over.w j) q.left (Over.w q)),
    sw (postcomp_precomp j.left (Over.w j) q.left (Over.w q))]
  exact key _ _

/-- Having one component in the image of a map of fibres passes along an invertible edge. -/
theorem subsingleton_range_mapπ₀_of_edge [Quasicategory B] (hW : leftFibrations W.hom)
    (hY : leftFibrations Y.hom) (q : Y ⟶ W) {x y : B _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge e)
    (h : (Set.range (mapπ₀ (overFibreMap q y))).Subsingleton) :
    (Set.range (mapπ₀ (overFibreMap q x))).Subsingleton := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const x := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).1]
  have h₁ : ι₁ ≫ K = SSet.const y := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).2]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e) (by simp [K, ← Category.assoc]) he
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hY.kanComplex_mapOver g
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY x
  have nat : ∀ {i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]} {z : B _⦋0⦌} (hi : i ≫ K = SSet.const z),
      postcomp K q.left (Over.w q) ≫ precomp i hi W.hom ≫ (pointIso W.hom z).hom =
        (precomp i hi Y.hom ≫ (pointIso Y.hom z).hom) ≫ overFibreMap q z := fun hi => by
    rw [reassoc_of% postcomp_precomp, pointIso_hom_naturality _ q.left (Over.w q)]
    rfl
  have hy := ((isEquivalence_iff_isWeakEquivalence _).1
    (isEquivalence_precomp_cylinder_one hW K hK h₁)).comp
      (HigherCat.isWeakEquivalence_of_isIso (pointIso W.hom y).hom)
  have hx := ((isEquivalence_iff_isWeakEquivalence _).1
    (isEquivalence_precomp_cylinder_zero hY K h₀)).comp
      (HigherCat.isWeakEquivalence_of_isIso (pointIso Y.hom x).hom)
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
  obtain ⟨m, rfl⟩ := hx.bijective_mapπ₀.2 a
  obtain ⟨m', rfl⟩ := hx.bijective_mapπ₀.2 a'
  obtain ⟨m, rfl⟩ := π₀.mk_surjective m
  obtain ⟨m', rfl⟩ := π₀.mk_surjective m'
  have sw : ∀ {A A' A'' C : SSet.{u}} {f : A ⟶ A'} {g : A' ⟶ C} {f' : A ⟶ A''} {g' : A'' ⟶ C},
      f ≫ g = f' ≫ g' → ∀ v, mapπ₀ g (π₀.mk (f.app _ v)) = mapπ₀ g' (π₀.mk (f'.app _ v)) :=
    fun {A _ _ C _ _ _ _} h v => congrArg (fun m : A ⟶ C => mapπ₀ m (π₀.mk v)) h
  rw [mapπ₀_mk, mapπ₀_mk]
  refine ((sw (nat h₀) m).symm.trans (congrArg _ (hy.bijective_mapπ₀.1 ?_))).trans (sw (nat h₀) m')
  rw [sw (nat h₁), sw (nat h₁)]
  exact h ⟨_, rfl⟩ ⟨_, rfl⟩

end SSet

namespace SSet

/-- Loops at the value of a section are connected on both ends of an invertible edge at once. -/
theorem subsingleton_π₀_loops_section_of_edge {B : SSet.{u}} [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) (c : Over.mk (𝟙 B) ⟶ W) {x y : B _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsInvertibleEdge e)
    (h : ∀ v : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) y),
      v ≫ pullback.fst _ _ = SSet.const (c.left.app _ y) →
      Subsingleton (π₀ (HigherCat.hoPullback v v)))
    (w : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) x))
    (hw : w ≫ pullback.fst _ _ = SSet.const (c.left.app _ x)) :
    Subsingleton (π₀ (HigherCat.hoPullback w w)) := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const x := by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).1]
  have h₁ : ι₁ ≫ K = SSet.const y := by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp, (yonedaEquiv_symm_edge_app e).2]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e) (by simp [K, ← Category.assoc]) he
  have := hW.kanComplex_mapOver K
  have := hW.kanComplex_mapOver (SSet.const x : Δ[0] ⟶ B)
  have := hW.kanComplex_mapOver (SSet.const y : Δ[0] ⟶ B)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW x
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW y
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  let u := sectionValues c K
  have key : ∀ {i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]} {z : B _⦋0⦌} (hi : i ≫ K = SSet.const z),
      (u ≫ precomp i hi W.hom ≫ (pointIso W.hom z).hom) ≫ pullback.fst _ _ =
        SSet.const (c.left.app _ z) := by
    intro i z hi
    rw [← Category.assoc u, sectionValues_precomp, sectionValues_pointIso_fst]
  have hwe : w = u ≫ precomp ι₀ h₀ W.hom ≫ (pointIso W.hom x).hom :=
    pullback.hom_ext (hw.trans (key h₀).symm) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hx := ((isEquivalence_iff_isWeakEquivalence _).1
    (isEquivalence_precomp_cylinder_zero hW K h₀)).comp
      (HigherCat.isWeakEquivalence_of_isIso (pointIso W.hom x).hom)
  have hy := ((isEquivalence_iff_isWeakEquivalence _).1
    (isEquivalence_precomp_cylinder_one hW K hK h₁)).comp
      (HigherCat.isWeakEquivalence_of_isIso (pointIso W.hom y).hom)
  have := h _ (key h₁)
  have : Subsingleton (π₀ (HigherCat.hoPullback u u)) :=
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hy
      (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.1.subsingleton
  exact (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_id Δ[0]) (HigherCat.isWeakEquivalence_id Δ[0]) hx
    (hwe.symm.trans (Category.id_comp w).symm)
    (hwe.symm.trans (Category.id_comp w).symm)).bijective_mapπ₀.2.subsingleton

end SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {X Y : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Loops at the value of a section over isomorphic algebras are connected at once. -/
theorem subsingleton_π₀_loops_algebraFibre_of_bijective (hX : leftFibrations X.hom)
    (c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ X) {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥)
    (g : A ⟶ B) (hg : Function.Bijective g.hom.toAlgHom)
    (h : ∀ y : Δ[0] ⟶ algebraFibre X B,
      y ≫ pullback.fst _ _ = SSet.const (c.left.app _ (resolvedPoint B)) →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)))
    (w : Δ[0] ⟶ algebraFibre X A)
    (hw : w ≫ pullback.fst _ _ = SSet.const (c.left.app _ (resolvedPoint A))) :
    Subsingleton (SSet.π₀ (HigherCat.hoPullback w w)) := by
  have := animatedAlgebras.quasicategory k
  exact SSet.subsingleton_π₀_loops_section_of_edge hX c _
    (InfinityCat.IsInvertibleEdge.map (isHomologyBijective_resolutionMap_of_bijective hA hB g hg
      ).isInvertibleEdge (toAnimated k)) h w hw

section Split

variable (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]

/-- A map to a left fibration local along the square of `T ⊕ N[m]`, from one with contractible
fibres over discrete algebras, has one component in its image over `T ⊕ N[m]` when the loops over
`T ⊕ N[m + 1]` at the image of the value of a section are connected. -/
theorem subsingleton_range_mapπ₀_squareZeroShift (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (m : ℕ)
    (hs : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hd : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y B)))
    (q : Y ⟶ X) (c : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Y)
    (h : ∀ y : Δ[0] ⟶ algebraFibre X (squareZeroShift k T N (m + 1 : ℕ)),
      y ≫ pullback.fst _ _ = SSet.const
        ((c ≫ q).left.app _ (resolvedPoint (squareZeroShift k T N (m + 1 : ℕ)))) →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback y y))) :
    (Set.range (SSet.mapπ₀
      (overFibreMap q (resolvedPoint (squareZeroShift k T N (m : ℕ)))))).Subsingleton := by
  let S := splitSquareZero k T N m
  have := fun (B : CommDGAlgCat.{u} k) => InfinityCat.kanComplex_fibre_of_leftFibration hY
    (resolvedPoint B)
  have := HigherCat.subsingleton_π₀_stdSimplex_zero.{u + 1}
  have := HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero.{u + 1}.bijective_mapπ₀.2.subsingleton
  have conn : ∀ {K : SSet.{u + 1}}, HigherCat.IsWeakEquivalence (toUnit K) →
      Subsingleton (SSet.π₀ K) := fun hK =>
    hK.bijective_mapπ₀.1.subsingleton
  have hl := conn (isWeakEquivalence_toUnit_splitSquareZero_cover T N hY hd (Int.natCast_nonneg m))
  have hr := conn (hd _ (splitSquareZero_quotient_discrete k T N m))
  have hbase : ∀ y : Δ[0] ⟶ algebraFibre X S.base,
      y ≫ pullback.fst _ _ = SSet.const ((c ≫ q).left.app _ (resolvedPoint S.base)) →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback y y)) :=
    subsingleton_π₀_loops_algebraFibre_of_bijective hX (c ≫ q)
      (splitSquareZero_base_connective T N (Int.natCast_nonneg m))
      (squareZeroShift_connective k T N (Int.natCast_nonneg (m + 1)))
      (splitBaseMap k T N m) (splitBaseMap_bijective k T N m) h
  have key := @SSet.IsLocalAlong.subsingleton_range_mapπ₀_apex _ _ _ _ _ _
    (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)) hX hY hs
    (leftAnodyne_const_asSmall WithInitial.starInitial)
    (by rw [squareCone_diagram_app]; exact hl) (by rw [squareCone_diagram_app]; exact hr) q c
    (by rw [squareCone_diagram_app]; exact hbase)
  change (Set.range (SSet.mapπ₀ (overFibreMap q
    ((resolvedDiagram (coneFunctor S.squareCone)).app _ _)))).Subsingleton at key
  rw [resolvedDiagram_app] at key
  exact key

/-- Having one component in the image of a map of fibres holds over isomorphic algebras at
once. -/
theorem subsingleton_range_mapπ₀_algebraFibre_of_bijective (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (q : Y ⟶ X) {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → A.obj.deg i = ⊥) (hB : ∀ i : ℤ, i < 0 → B.obj.deg i = ⊥)
    (g : A ⟶ B) (hg : Function.Bijective g.hom.toAlgHom)
    (h : (Set.range (SSet.mapπ₀ (overFibreMap q (resolvedPoint B)))).Subsingleton) :
    (Set.range (SSet.mapπ₀ (overFibreMap q (resolvedPoint A)))).Subsingleton := by
  have := animatedAlgebras.quasicategory k
  exact SSet.subsingleton_range_mapπ₀_of_edge hX hY q _
    (InfinityCat.IsInvertibleEdge.map (isHomologyBijective_resolutionMap_of_bijective hA hB g hg
      ).isInvertibleEdge (toAnimated k)) h

end Split

/-- **Equivalences over animated algebras from split extensions.** -/
theorem isEquivalenceOver_of_splitExtensions
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hX : leftFibrations X.hom)
    (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (hlX : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) X ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) X)
    (hlY : ∀ (A : CommDGAlgCat.{u} k) (hA : ∀ i < 0, A.obj.deg i = ⊥), IsSemifree A →
      SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) Y ∧
        ∀ n, SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) Y)
    (hsX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) X)
    (hsY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ),
      SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N m).squareCone) Y)
    (hdX : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre X B)))
    (hdY : ∀ B : CommDGAlgCat.{u} k, (∀ i ≠ 0, B.obj.deg i = ⊥) →
      HigherCat.IsWeakEquivalence (toUnit (algebraFibre Y B)))
    (hcX : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre X (squareZeroShift k T N m))))
    (hcY : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (algebraFibre Y (squareZeroShift k T N m))))
    (hone : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      Function.Bijective
        (SSet.mapπ₀ (overFibreMap f (resolvedPoint (squareZeroShift k T N (1 : ℕ)))))) :
    IsEquivalenceOver X.hom Y.hom f.left :=
  have := animatedAlgebras.quasicategory k
  isEquivalenceOver_of_isWeakEquivalence_fibres hX hY f
    (isWeakEquivalence_fibre_of_splitExtensions hT hX hY f hlX hlY hsX hsY hdX hdY hcX hcY hone)

end DerivedGeometry

end
