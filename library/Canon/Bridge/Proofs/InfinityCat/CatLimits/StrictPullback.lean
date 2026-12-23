import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeFibreRestriction
import Canon.Bridge.Proofs.InfinityCat.CatLimits.PointFibre
import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Strict pullbacks of mapping objects give pullback squares in a coherent nerve

Let `S` be a commutative square in the category underlying a simplicial category with Kan mapping
objects.  If the mapping objects out of every object turn `S` into a pullback square in which one
of the maps to the last corner is a Kan fibration, then `S` is a pullback square of the coherent
nerve: the cones over the cospan with a given apex are the pullback of the cones over the arms,
and the cones over an arm are the maps to its source.

## Main results

* `SSet.Ulift.fibration_map`: a lifted Kan fibration is a Kan fibration.
* `CoherentNerve.isPullbackSquare_strictSquare`.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits HomotopicalAlgebra InfinityCat
open SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

namespace SSet.Ulift

/-- A lifted Kan fibration is a Kan fibration. -/
theorem fibration_map {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (SSet.uliftFunctor.{v, u}.map p) := by
  rw [fibration_iff]
  intro A₀ B₀ j hj
  simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  suffices h : HasLiftingProperty (SSet.uliftFunctor.{v, u}.map Λ[n + 1, i].ι)
      (SSet.uliftFunctor.{v, u}.map p) from
    HasLiftingProperty.of_arrow_iso_left (hornArrowIso.{v} i) _
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨f, rfl⟩ := fullyFaithful.{v}.map_surjective f
  obtain ⟨g, rfl⟩ := fullyFaithful.{v}.map_surjective g
  have sq' : CommSq f Λ[n + 1, i].ι p g := ⟨fullyFaithful.{v}.map_injective (by
    simpa only [Functor.map_comp] using sq.w)⟩
  exact ⟨⟨⟨SSet.uliftFunctor.{v, u}.map sq'.lift,
    by rw [← Functor.map_comp, sq'.fac_left],
    by rw [← Functor.map_comp, sq'.fac_right]⟩⟩⟩

/-- Lifting preserves monomorphisms. -/
theorem mono_map {E B : SSet.{u}} (p : E ⟶ B) [Mono p] :
    Mono (SSet.uliftFunctor.{v, u}.map p) := by
  have := fun m => (NatTrans.mono_iff_mono_app p).1 inferInstance m
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m => (CategoryTheory.mono_iff_injective _).2 ?_
  exact fun a b hab => ULift.ext _ _
    ((CategoryTheory.mono_iff_injective (p.app m)).1 (this m) (congrArg ULift.down hab))

end SSet.Ulift

/-- The two forms of the cylinder of a cone. -/
theorem SSet.coneCylinder_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    {d : SimplexCategoryᵒᵖ} (y : K.obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    (InfinityCat.coneCylinder c).app d (y, t) =
      (SSet.coneSpaceCylinder (SSet.yonedaEquiv.symm c)).app d
        (show ((Δ[0] ⊗ K) ⊗ Δ[1] : SSet.{u}).obj d from
          (((stdSimplex.isTerminalObj₀.from K).app d y, y), t)) :=
  congrArg (fun z : (Δ[0] : SSet.{u}).obj d =>
      (SSet.coneSpaceCylinder (SSet.yonedaEquiv.symm c)).app d
        (show ((Δ[0] ⊗ K) ⊗ Δ[1] : SSet.{u}).obj d from ((z, y), t)))
    (eq_of_stdSimplex_zero _ _)

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (S : Fin 2 × Fin 2 ⥤ C)

/-- The vertex of the coherent nerve at a corner of a strict square. -/
noncomputable abbrev cornerVertex (c : Fin 2 × Fin 2) : (SimplicialNerve C) _⦋0⦌ :=
  (strictSquare S).app _ (unitSquareVertex c.1 c.2)

/-- Composition with a map of the square, in the universe of the nerve. -/
noncomputable abbrev whiskerCorner (x : (SimplicialNerve C) _⦋0⦌) {c c' : Fin 2 × Fin 2}
    (h : c ≤ c') : homSpace x (cornerVertex S c) ⟶ homSpace x (cornerVertex S c') :=
  SSet.uliftFunctor.{u, v}.map (eHomWhiskerLeft SSet (point x) (S.map (homOfLE h)))

variable {K K' : SSet.{v}} (q : K ⟶ Δ[1] ⊗ Δ[1]) (x : (SimplicialNerve C) _⦋0⦌)

/-- The maps to a corner below a shape in the square give cones over the shape. -/
noncomputable def cornerCones (c : Fin 2 × Fin 2) (hc : IsBelow q c) :
    homSpace x (cornerVertex S c) ⟶ (coneFibre (squareDiagram S q) x : SSet.{max u v}) :=
  (squareCone S q c hc).toConeFibre (a := cornerVertex S c) x

/-- Restricting the cones of a corner gives the cones of this corner over the smaller shape. -/
theorem cornerCones_restrict (c : Fin 2 × Fin 2) (hc : IsBelow q c) (f : K' ⟶ K)
    {q' : K' ⟶ Δ[1] ⊗ Δ[1]} (h : f ≫ q = q') (hc' : IsBelow q' c) :
    cornerCones S q x c hc ≫ coneFibreMap x (SSet.uliftFunctor.{max u v, v}.map f)
        (map_comp_squareDiagram S q f h) = cornerCones S q' x c hc' := by
  subst h
  rw [← cancel_mono (coneFibre (squareDiagram S (f ≫ q)) x).ι, Category.assoc, coneFibreMap_ι,
    coneRestrict]
  exact (congrArg (fun g => cornerCones S q x c hc ≫ (coneFibre (squareDiagram S q) x).ι ≫ g)
    (Category.comp_id _)).trans
      ((squareCone S q c hc).toConeFibre_comp_coneSpaceMap (a := cornerVertex S c) x f)

/-- A smaller corner gives the cones of a larger one after composition. -/
theorem cornerCones_of_le {c c' : Fin 2 × Fin 2} (h : c ≤ c') (hc : IsBelow q c)
    (hc' : IsBelow q c') :
    cornerCones S q x c hc = whiskerCorner S x h ≫ cornerCones S q x c' hc' := by
  refine Eq.trans ?_ ((squareCone S q c' hc').toConeFibre_precomp (a := cornerVertex S c)
    (a' := cornerVertex S c') x (S.map (homOfLE h))
    (eHomWhiskerLeft SSet (point x) (S.map (homOfLE h))) (eHomWhiskerLeft_app _ _))
  refine congrArg (fun U : StrictCone (squareDiagram S q) (S.obj c) =>
    U.toConeFibre (a := cornerVertex S c) x) (StrictCone.ext ?_)
  funext e σ j d s
  exact ((congrArg (constSimplex · d) ((congrArg S.map (Subsingleton.elim _ _)).trans
    (S.map_comp (homOfLE h) (homOfLE (hc' σ j.down))))).trans
      (sHomComp_constSimplex _ _ d).symm)

section Point

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- The spaces of maps in the universe of the nerve are Kan complexes. -/
theorem kanComplex_homSpace (x y : (SimplicialNerve C) _⦋0⦌) : KanComplex (homSpace x y) :=
  (SSet.Ulift.kanComplex_iff.{u} _).2 inferInstance

/-- The cones of a corner over a point at this corner form the maps to it. -/
theorem isWeakEquivalence_cornerCones_point (q : (Δ[0] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1])
    {c : Fin 2 × Fin 2} (h : squareVertices (q.app _ StrictCone.pointVertex) 0 = c)
    (hc : IsBelow q c) : Canon.IsWeakEquivalence (cornerCones S q x c hc) := by
  subst h
  have := kanComplex_homSpace x
  refine StrictCone.isWeakEquivalence_toConeFibre_of_point _ _ x (𝟙 _) (fun d w => ?_)
    (cast (congrArg Canon.IsWeakEquivalence (SSet.uliftFunctor.{u, v}.map_id _)).symm
      (.of_isIso (𝟙 _)))
  refine ((congrArg (sComp w) ((congrArg (constSimplex · d) ?_).trans
    (constSimplex_id _ d))).trans (sComp_id w)).symm
  refine (Equiv.symm_apply_eq _).2 ((congrArg (constSimplex · (op ⦋0⦌)) ?_).trans
    (constSimplex_zero _))
  exact (congrArg S.map (Subsingleton.elim _ _)).trans (S.map_id _)

/-- The retraction of the lifted interval to its start. -/
noncomputable def intervalRetract :
    SSet.uliftFunctor.{max u v, v}.obj (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶
      SSet.uliftFunctor.{max u v, v}.obj (Δ[1] : SSet.{v}) :=
  (SSet.Ulift.simplexIso.{max u v} ⦋1⦌).hom ▷ Δ[1] ≫ squareMin ≫
    (SSet.Ulift.simplexIso.{max u v} ⦋1⦌).inv

/-- The cones of a corner over an edge from this corner form the maps to it. -/
theorem isWeakEquivalence_cornerCones_edge (q : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1])
    {c : Fin 2 × Fin 2}
    (h : squareVertices ((stdSimplex.δ 1 ≫ q).app _ StrictCone.pointVertex) 0 = c)
    (hc : IsBelow q c) : Canon.IsWeakEquivalence (cornerCones S q x c hc) := by
  let v₀ : (Δ[0] : SSet.{v}) ⟶ Δ[1] := stdSimplex.δ 1
  let j := SSet.uliftFunctor.{max u v, v}.map v₀
  have : Mono j := SSet.Ulift.mono_map v₀
  have hmem : ∀ {d : SimplexCategoryᵒᵖ}
      (a : (SSet.uliftFunctor.{max u v, v}.obj (Δ[1] : SSet.{v})).obj d),
      a ∈ (Subcomplex.range j).obj d ↔ ∀ l, stdSimplex.asOrderHom a.down l = 0 := by
    refine fun {d} a => ⟨?_, fun ha => ?_⟩
    · rintro ⟨z, rfl⟩ l
      exact (by decide : ∀ k : Fin 1, (1 : Fin 2).succAbove k = 0) _
    · refine ⟨⟨stdSimplex.objMk (OrderHom.const _ 0)⟩, ULift.ext _ _ ?_⟩
      exact SSet.stdSimplex.ext _ _ fun l => (ha l).symm
  have h₁ : ι₁ ≫ intervalRetract.{v, u} = 𝟙 _ := by
    ext d a
    refine ULift.ext _ _ (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact min_eq_left (Fin.le_last _)
  have hW : (Subcomplex.range j).unionProd Λ[1, 0] ≤
      (Subcomplex.range j).preimage intervalRetract.{v, u} := by
    intro d ⟨a, t⟩ hat
    refine (hmem _).2 fun l => le_antisymm ?_ (Fin.zero_le _)
    change min (stdSimplex.asOrderHom a.down l) (stdSimplex.asOrderHom t l) ≤ 0
    rcases hat with ⟨-, ht⟩ | ⟨ha, -⟩
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      by_contra hne
      refine ht (Set.eq_univ_of_forall fun k => ?_)
      rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨l, Fin.eq_one_of_ne_zero _ hne⟩
    · exact (min_le_left _ _).trans (le_of_eq ((hmem a).1 ha l))
  have hr := rlp_coneFibreMap_of_deformation_range x j intervalRetract h₁ hW
    (map_comp_squareDiagram S q v₀ rfl)
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_rlp hr)).1 ?_
  have hb : IsBelow (v₀ ≫ q) c := fun y l => hc (v₀.app _ y) l
  rw [cornerCones_restrict S q x c hc v₀ rfl hb]
  exact isWeakEquivalence_cornerCones_point S x _ h hb

end Point

/-- The cospan of the unit square. -/
noncomputable def cospanShape : (Λ[2, 2] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] := ι₁ ≫ cospanCollapse

/-- The vertices of the cospan of the unit square. -/
theorem cospanShape_apply {d : SimplexCategoryᵒᵖ} (y : (Λ[2, 2] : SSet.{v}).obj d)
    (l : Fin (d.unop.len + 1)) :
    squareVertices (cospanShape.app d y) l = cospanCorner (stdSimplex.asOrderHom y.1 l) :=
  (cospanCollapse_apply y _ l).trans
    (Prod.ext (min_eq_left (Fin.le_last _)) (min_eq_left (Fin.le_last _)))

/-- The first arm of the cospan. -/
noncomputable abbrev armShape₀ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] := horn₂₂.ι₀₂ ≫ cospanShape

/-- The second arm of the cospan. -/
noncomputable abbrev armShape₁ : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] := horn₂₂.ι₁₂ ≫ cospanShape

/-- The end of the arms of the cospan. -/
noncomputable abbrev endShape : (Δ[0] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] := stdSimplex.δ 0 ≫ armShape₀

theorem isBelow_cospanShape : IsBelow cospanShape.{v} (0, 0) :=
  fun _ _ => ⟨Fin.zero_le _, Fin.zero_le _⟩

theorem isBelow_armShape₀ : IsBelow armShape₀.{v} (1, 0) := fun z l =>
  le_of_le_of_eq ((by decide : ∀ k : Fin 2, ((1, 0) : Fin 2 × Fin 2) ≤
    cospanCorner ((1 : Fin 3).succAbove k)) (stdSimplex.asOrderHom z l))
    (cospanShape_apply (horn₂₂.ι₀₂.app _ z) l).symm

theorem isBelow_armShape₁ : IsBelow armShape₁.{v} (0, 1) := fun z l =>
  le_of_le_of_eq ((by decide : ∀ k : Fin 2, ((0, 1) : Fin 2 × Fin 2) ≤
    cospanCorner ((0 : Fin 3).succAbove k)) (stdSimplex.asOrderHom z l))
    (cospanShape_apply (horn₂₂.ι₁₂.app _ z) l).symm

theorem isBelow_endShape : IsBelow endShape.{v} (1, 1) := fun z l =>
  le_of_le_of_eq ((by decide : ∀ k : Fin 1, ((1, 1) : Fin 2 × Fin 2) ≤
    cospanCorner ((1 : Fin 3).succAbove ((0 : Fin 2).succAbove k))) (stdSimplex.asOrderHom z l))
    (cospanShape_apply (horn₂₂.ι₀₂.app _ ((stdSimplex.δ 0).app _ z)) l).symm

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- Pullback squares of mapping objects with a fibration make the cones over the cospan the maps
to the first corner. -/
theorem isWeakEquivalence_cornerCones_cospan
    (h : IsPullback
      (eHomWhiskerLeft SSet (point x) (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))))
      (eHomWhiskerLeft SSet (point x) (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))))
      (eHomWhiskerLeft SSet (point x) (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))
      (eHomWhiskerLeft SSet (point x) (S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1))))))
    (hfib : Fibration (eHomWhiskerLeft SSet (point x)
      (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))) :
    Canon.IsWeakEquivalence (cornerCones S cospanShape x (0, 0) isBelow_cospanShape) := by
  have := kanComplex_homSpace x
  have := fun {K : SSet.{max u v}} (p : K ⟶ SimplicialNerve C) => kanComplex_coneFibre x p
  have := hfib
  have : Fibration (whiskerCorner S x (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1))) :=
    @SSet.Ulift.fibration_map.{u, v} _ _ _ hfib
  have hend : stdSimplex.δ 0 ≫ armShape₁ = endShape.{v} := by
    exact horn₂₂.isPushout.w_assoc.{v} cospanShape |>.symm
  have := SSet.Ulift.mono_map.{max u v} (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
  have : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{u, v} :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u, v}))
  have := fibration_coneFibreMap x (SSet.uliftFunctor.{max u v, v}.map (stdSimplex.δ (0 : Fin 2)))
    (map_comp_squareDiagram S armShape₀.{v} (stdSimplex.δ 0) rfl)
  have hsq := isPullback_coneFibreMap x
    (horn₂₂.isPushout.{v}.map SSet.uliftFunctor.{max u v, v})
    (map_comp_squareDiagram S cospanShape horn₂₂.ι₀₂ rfl)
    (map_comp_squareDiagram S cospanShape horn₂₂.ι₁₂ rfl)
    (map_comp_squareDiagram S armShape₀ (stdSimplex.δ 0) rfl)
    (map_comp_squareDiagram S armShape₁ (stdSimplex.δ 0) hend)
  have h₀ : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  have h₁ : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) := by decide
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 (Export.isWeakEquivalence_of_isPullback_cospan
    (f := whiskerCorner S x h₀) (g := whiskerCorner S x h₁)
    (α := cornerCones S armShape₀ x (1, 0) isBelow_armShape₀)
    (β := cornerCones S armShape₁ x (0, 1) isBelow_armShape₁)
    (γ := cornerCones S endShape x (1, 1) isBelow_endShape)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_cornerCones_edge S x _ ?_ _))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_cornerCones_edge S x _ ?_ _))
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_cornerCones_point S x _ ?_ _))
    ?_ ?_ (h.map SSet.uliftFunctor.{u, v}) hsq ?_ ?_)
  · exact (cospanShape_apply _ _).trans (by decide)
  · exact (cospanShape_apply _ _).trans (by decide)
  · exact (cospanShape_apply _ _).trans (by decide)
  · have hb : IsBelow endShape.{v} (1, 0) := fun z l => isBelow_armShape₀ _ l
    exact (cornerCones_of_le S _ x (by decide) hb isBelow_endShape).symm.trans
      (cornerCones_restrict S _ x _ isBelow_armShape₀ _ rfl hb).symm
  · have hb : IsBelow endShape.{v} (0, 1) := fun z l =>
      le_trans (by decide) (isBelow_endShape z l)
    exact (cornerCones_of_le S _ x (by decide) hb isBelow_endShape).symm.trans
      (cornerCones_restrict S _ x _ isBelow_armShape₁ _ hend hb).symm
  · have hb : IsBelow armShape₀.{v} (0, 0) := fun z l => isBelow_cospanShape _ l
    exact (cornerCones_restrict S _ x _ isBelow_cospanShape _ rfl hb).trans
      (cornerCones_of_le S _ x (by decide) hb isBelow_armShape₀)
  · have hb : IsBelow armShape₁.{v} (0, 0) := fun z l => isBelow_cospanShape _ l
    exact (cornerCones_restrict S _ x _ isBelow_cospanShape _ rfl hb).trans
      (cornerCones_of_le S _ x (by decide) hb isBelow_armShape₁)

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The images of equal pairs of corners under a square. -/
theorem sigma_map_constSimplex_congr {a b a' b' : Fin 2 × Fin 2} (ha : a = a') (hb : b = b')
    (h : a ≤ b) (h' : a' ≤ b') (d : SimplexCategoryᵒᵖ) :
    (⟨S.obj a, S.obj b, constSimplex (S.map (homOfLE h)) d⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨S.obj a', S.obj b', constSimplex (S.map (homOfLE h')) d⟩ := by
  subst ha hb
  rfl

omit [∀ X Y : C, KanComplex (sHom X Y)] in
/-- The values of a degenerate simplex of the coherent nerve on a vertex. -/
theorem sigma_map_vertex (a : (SimplicialNerve C) _⦋0⦌) {e : SimplexCategoryᵒᵖ}
    {g : op ⦋0⦌ ⟶ e} {F : (SimplicialNerve C).obj e} (hF : F = (SimplicialNerve C).map g a)
    (i j : ULift.{v} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ} (w : (Chains i j).obj d) :
    (⟨F.obj ⟨i⟩, F.obj ⟨j⟩, (F.map ⟨i⟩ ⟨j⟩).app d w⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨point a, point a, constSimplex (𝟙 _) d⟩ := by
  subst hF
  have : Subsingleton (ULift.{v} (Fin ((op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
    ⟨fun x y => ULift.ext _ _ (@Subsingleton.elim (Fin 1) _ x.down y.down)⟩
  refine (map_app_sigma_congr a (Chains.id ⟨0⟩ d) (Chains.push g.unop.toOrderHom.uliftMap w)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) fun m => Set.ext fun z =>
      ⟨fun _ => ?_, fun _ => ?_⟩).trans
        (congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj d))
          ((map_app_id a ⟨0⟩ d).trans (constSimplex_id _ d).symm))
  · exact Subsingleton.elim ⟨0⟩ z ▸ ((Chains.id _ d).obj m).left
  · exact Subsingleton.elim _ z ▸ (Chains.push _ _ |>.obj m).left

/-- **A strict pullback of mapping objects, with a fibration, gives a pullback square of the
coherent nerve.** -/
theorem isPullbackSquare_strictSquare
    (h : ∀ T : C, IsPullback
      (eHomWhiskerLeft SSet T (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)))))
      (eHomWhiskerLeft SSet T (S.map (homOfLE (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)))))
      (eHomWhiskerLeft SSet T (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))
      (eHomWhiskerLeft SSet T (S.map (homOfLE (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1))))))
    (hfib : ∀ T : C, Fibration (eHomWhiskerLeft SSet T
      (S.map (homOfLE (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)))))) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (strictSquare S))
      ((unitSquareTriangle 1 0).map (strictSquare S)) := by
  let a := cornerVertex S (0, 0)
  let p := squareDiagram S cospanShape
  let U := squareCone S cospanShape (0, 0) isBelow_cospanShape
  have := fun x => kanComplex_homSpace (C := C) x a
  have hlim := StrictCone.isLimitOfDiagram_of_isWeakEquivalence_toConeFibre (a := a) U
    fun x => isWeakEquivalence_cornerCones_cospan S x (h _) (hfib _)
  let c := (StrictCone.coneMap (a := a) U).app _ (overVertex.idVertex a)
  let e : (Λ[2, 2] : SSet.{max u v}) ≅ SSet.uliftFunctor.{max u v, v}.obj Λ[2, 2] :=
    (Arrow.leftFunc.mapIso (SSet.Ulift.hornArrowIso.{max u v, v} (2 : Fin 3))).symm
  have : IsIso (ShapeIso.coneSpaceMap e.hom p) := by
    have := ShapeIso.isIso_pre_app e (sHom Δ[1] (SimplicialNerve C))
    have := ShapeIso.isIso_pre_app e (sHom Δ[0] (SimplicialNerve C))
    have : IsIso (𝟙 (SimplicialNerve C)) := inferInstance
    unfold ShapeIso.coneSpaceMap
    apply pullback.map_isIso
  let c' := (ShapeIso.coneSpaceMap e.hom p).app _ c
  have hc' : IsLimitCone c' :=
    (isHomTerminal_iff_of_iso (asIso (ShapeIso.coneSpaceMap e.hom p)) c).2 hlim
  have hfin := (isLimitCone_iff_isFinalCone c').1 hc'
  have hcyl : InfinityCat.coneCylinder c' = cospanCollapse ≫ strictSquare S := by
    have hc : SSet.coneSpaceCylinder (SSet.yonedaEquiv.symm c') =
        ((Δ[0] : SSet.{max u v}) ◁ e.hom) ▷ Δ[1] ≫
          ((SSet.yonedaEquiv.symm (overVertex.idVertex a) ▷ _) ▷ Δ[1]) ≫
            StrictCone.cylinder (a := a) U := by
      refine (congrArg SSet.coneSpaceCylinder (yonedaEquiv_symm_comp _ _).symm).trans
        ((coneSpaceCylinder_comp_coneSpaceMap _ _).trans (congrArg (_ ≫ ·) ?_))
      exact (congrArg SSet.coneSpaceCylinder (yonedaEquiv_symm_comp _ _).symm).trans
        ((SSet.coneSpaceCylinder_comp _ _).trans
          (congrArg (_ ≫ ·) (StrictCone.coneSpaceCylinder_coneMap (a := a) U)))
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_
    refine (SSet.coneCylinder_app c' y t).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hc d) _).trans ?_)
    refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ k s => ?_
    have hij : i.down ≤ j.down := (s.obj 0).left_le j (s.obj 0).right
    let sv := squareVertices (cospanCollapse.app d (y, t))
    refine Eq.trans ?_ (congrArg (fun w => (⟨S.obj (sv i.down), S.obj (sv j.down), w⟩ :
      Σ X Y : C, (sHom X Y).obj k)) (constMap_app (CoherentNerve.down.{v} _ ⋙ sv.monotone.functor ⋙ S)
        (SimplicialThickening.mk i) (SimplicialThickening.mk j) hij k s)).symm
    let D := StrictCone.joinData (a := a) U
      ((((SSet.yonedaEquiv.symm (overVertex.idVertex a)).app d
        ((stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{max u v})).app d y),
        e.hom.app d y), t))
    change (⟨D.functor.obj ⟨i⟩, D.functor.obj ⟨j⟩, (D.functor.map ⟨i⟩ ⟨j⟩).app k s⟩ :
      Σ X Y : C, (sHom X Y).obj k) =
        ⟨S.obj (sv i.down), S.obj (sv j.down), constSimplex (S.map (homOfLE (sv.monotone hij))) k⟩
    have hsv : ∀ l : Fin (d.unop.len + 1), sv l =
        (min (cospanCorner (stdSimplex.asOrderHom y.1 l)).1 (stdSimplex.asOrderHom t l),
          min (cospanCorner (stdSimplex.asOrderHom y.1 l)).2 (stdSimplex.asOrderHom t l)) :=
      cospanCollapse_apply y t
    have hzero : ∀ l : Fin (d.unop.len + 1), stdSimplex.asOrderHom t l = 0 → sv l = (0, 0) :=
      fun l hl => (hsv l).trans (by
        rw [hl]
        exact Prod.ext (min_eq_right (Fin.zero_le _)) (min_eq_right (Fin.zero_le _)))
    have hone : ∀ l : Fin (d.unop.len + 1), stdSimplex.asOrderHom t l = 1 →
        squareVertices (cospanShape.app d (e.hom.app d y).down) l = sv l := fun l hl =>
      (cospanShape_apply _ l).trans ((hsv l).trans (by
        rw [hl]
        exact Prod.ext (min_eq_left (Fin.le_last _)) (min_eq_left (Fin.le_last _)))).symm
    let θ : d.unop ⟶ ⦋0⦌ :=
      stdSimplex.objEquiv ((stdSimplex.isTerminalObj₀.from (Λ[2, 2] : SSet.{max u v})).app d y)
    have hD : D.src = (SimplicialNerve C).map
        ((SimplexCategory.σ 0).op ≫ (overVertex.extendLast θ).op) a := by
      rw [Functor.map_comp_apply]
      rfl
    have hsrc : ∀ (a' b' : ULift.{v} (Fin (d.unop.len + 2))) (w : (Chains a' b').obj k),
        (⟨D.src.obj ⟨a'⟩, D.src.obj ⟨b'⟩, (D.src.map ⟨a'⟩ ⟨b'⟩).app k w⟩ :
          Σ X Y : C, (sHom X Y).obj k) =
          ⟨S.obj (0, 0), S.obj (0, 0), constSimplex (𝟙 _) k⟩ := fun a' b' w =>
      sigma_map_vertex a (e := op ⦋d.unop.len + 1⦌) (F := D.src) hD a' b' w
    have hle : D.cut i ≤ D.cut j := D.cut.monotone (Chains.le_of_chain s)
    rcases Fin.exists_fin_two.1 ⟨D.cut i, rfl⟩ with hi | hi <;>
      rcases Fin.exists_fin_two.1 ⟨D.cut j, rfl⟩ with hj | hj
    · refine (D.functor_sigma i j le_rfl hi hj s).trans ((hsrc _ _ _).trans ?_)
      exact ((congrArg (fun g => (⟨_, _, constSimplex g k⟩ : Σ X Y : C, (sHom X Y).obj k))
        (S.map_id _).symm).trans (sigma_map_constSimplex_congr S (hzero _ hi).symm
          (hzero _ hj).symm le_rfl (sv.monotone hij) k))
    · refine (D.functor_sigma i j (Fin.zero_le _) hi hj s).trans ?_
      refine (sigma_sComp_congr ((sigma_castTarget _ _).trans (hsrc _ _ _)) rfl).trans ?_
      refine (congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj k))
        ((congrArg (sComp · _) (constSimplex_id _ k)).trans (sId_comp _))).trans ?_
      exact sigma_map_constSimplex_congr S (hzero _ hi).symm (hone _ hj) _ _ k
    · exact absurd hle (by rw [hi, hj]; decide)
    · refine (D.functor_sigma i j le_rfl hi hj s).trans ?_
      exact (congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : C, (sHom X Y).obj k))
        (constMap_app (CoherentNerve.down.{v} _ ⋙
          (squareVertices (cospanShape.app d (e.hom.app d y).down)).monotone.functor ⋙ S)
          (SimplicialThickening.mk i) (SimplicialThickening.mk j) hij k s)).trans
        (sigma_map_constSimplex_congr S (hone _ hi) (hone _ hj) _ _ k)
  have hapex : coneApex c' = (strictSquare S).app _ (unitSquareVertex 0 0) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (coneSpaceMap_comp_snd e.hom p) _) c).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (StrictCone.coneMap_snd (a := a) U) _)
        (overVertex.idVertex a)).trans ?_)
    exact ((SimplicialNerve C).map_comp_apply _ _ a).symm.trans
      ((congrArg (fun g => (SimplicialNerve C).map (Quiver.Hom.op g) a)
        (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans ((SimplicialNerve C).map_id_apply _ _))
  rw [hcyl, hapex] at hfin
  exact (isPullbackSquare_iff_isFinalCone _).2 hfin

end CoherentNerve
