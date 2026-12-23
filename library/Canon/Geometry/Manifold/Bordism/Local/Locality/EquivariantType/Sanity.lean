import Canon.Geometry.Manifold.Bordism.Local.Embedded.Sanity
import Canon.Geometry.Manifold.Bordism.Local.Locality.EquivariantType
import Canon.Geometry.Manifold.Bordism.Local.Locality.Sanity
import Canon.Lemmas.Manifold.LinearEdges
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

noncomputable section

/-!
# Checks of the functor `C_d` and of its ingredients

The smooth singular group of `GL(d)` has the linear automorphisms as its vertices, joined by smooth
paths: for positive `d` it has two components, by the sign of the determinant. The restriction `r`
evaluates on trivial families; on representables its action is a translation from the right. The
augmentations of the Čech nerves of good open covers are weak equivalences, the maps from a presheaf
without simplices to one with a simplex are none. The functor `C_d` is the composite of any choice
of the two derived functors.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf MonoidalCategory Simplicial
open SimplicialGroupAction CartesianSpace StructuredManifoldSite
open scoped Manifold ContDiff

namespace StructuredManifoldSite.EquivariantTypeSanity

/-- Every linear automorphism is a vertex of `Sing GL(d)`. -/
theorem exists_vertex (d : ℕ) (a : LinearAut d) :
    ∃ g : (smoothSingGL d).obj (op ⦋0⦌), ∀ t, g.1 t = a :=
  ⟨⟨fun _ => a, contMDiff_const, contMDiff_const⟩, fun _ => rfl⟩

/-- The product in `Sing GL(d)` is pointwise. -/
theorem mul_apply (d : ℕ) (n : SimplexCategoryᵒᵖ) (g h : (smoothSingGL d).obj n) (t) :
    (g * h).1 t = g.1 t * h.1 t :=
  rfl

/-- The simplicial operators of `Sing GL(d)` precompose with the affine maps. -/
theorem map_apply (d : ℕ) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (g : (smoothSingGL d).obj n) (t) :
    ((smoothSingGL d).map θ g).1 t = g.1 (ExtendedSimplex.cosimplicial.map θ.unop t) :=
  rfl

/-- The point that is the extended `0`-simplex. -/
abbrev vertexPoint : (ExtendedSimplex.cartesianSpace 0).carrier := ⟨0, trivial⟩

/-- The faces of the extended `1`-simplex are the points `0` and `1` of the line. -/
theorem face_eq (i : Fin 2) :
    ExtendedSimplex.cosimplicial.map (SimplexCategory.δ i) vertexPoint =
      linePoint (if i = 0 then 1 else 0) := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ i).toOrderHom
    ((ExtendedSimplex.chart 0).symm 0).1 (Fin.succ k) = if i = 0 then 1 else 0
  have h := ((ExtendedSimplex.chart 0).symm 0).2
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h ⊢
  fin_cases i <;> fin_cases k
  · exact (if_pos rfl).trans h
  · exact if_neg (by decide)

/-- Two vertices of `Sing GL(d)` are joined by an edge exactly when their determinants have the same
sign. -/
theorem nonempty_edge_iff (d : ℕ) (g h : (smoothSingGL d).obj (op ⦋0⦌)) :
    Nonempty (SSet.Edge (X := smoothSingGL d ⋙ CategoryTheory.forget GrpCat) g h) ↔
      0 < (g.1 vertexPoint).val.det * (h.1 vertexPoint).val.det := by
  have hv : ∀ (i : Fin 2) (p : (smoothSingGL d).obj (op ⦋1⦌)) (x : (smoothSingGL d).obj (op ⦋0⦌)),
      (smoothSingGL d).map (SimplexCategory.δ i).op p = x ↔
        p.1 (linePoint (if i = 0 then 1 else 0)) = x.1 vertexPoint := fun i p x => by
    rw [← face_eq]
    refine ⟨fun e => e ▸ rfl, fun e => Subtype.ext (funext fun t => ?_)⟩
    obtain rfl : t = vertexPoint := Subtype.ext (PiLp.ext fun k : Fin 0 => k.elim0)
    exact e
  rw [← exists_linearFamily_iff]
  exact ⟨fun ⟨e⟩ => ⟨e.edge, (hv 1 _ _).1 e.src_eq, (hv 0 _ _).1 e.tgt_eq⟩,
    fun ⟨p, h₀, h₁⟩ => ⟨SSet.Edge.mk p ((hv 1 _ _).2 h₀) ((hv 0 _ _).2 h₁)⟩⟩

/-- `Sing GL(d)` has two components for positive `d`, by the sign of the determinant. -/
theorem card_pi_zero {d : ℕ} (hd : 0 < d) :
    Nat.card (SSet.π₀ (smoothSingGL d ⋙ CategoryTheory.forget GrpCat)) = 2 := by
  let X : SSet.{0} := smoothSingGL d ⋙ CategoryTheory.forget GrpCat
  have hne : ∀ a : LinearAut d, a.val.det ≠ 0 := fun a =>
    left_ne_zero_of_mul_eq_one (det_val_mul_inv a)
  let sgn : SSet.π₀ X → Prop := SSet.π₀.lift
    (fun g : (smoothSingGL d).obj (op ⦋0⦌) => 0 < (g.1 vertexPoint).val.det) fun g h e => by
      have := (nonempty_edge_iff d g h).1 ⟨e⟩
      exact propext (pos_iff_pos_of_mul_pos this)
  have hs : Function.Bijective sgn := by
    refine ⟨fun x y hxy => ?_, fun P => ?_⟩
    · induction x with | _ g
      induction y with | _ h
      change (0 < (g.1 vertexPoint).val.det) = (0 < (h.1 vertexPoint).val.det) at hxy
      refine ((nonempty_edge_iff d g h).2 ?_).elim SSet.π₀.sound
      rcases (hne (g.1 vertexPoint)).lt_or_gt with hg | hg
      · exact mul_pos_of_neg_of_neg hg ((hne _).lt_or_gt.resolve_right fun hh =>
          hg.not_gt (hxy.mpr hh))
      · exact mul_pos hg (hxy.mp hg)
    · have hc : ∀ a : LinearAut d, ∃ x, sgn x = (0 < a.val.det) := fun a =>
        ⟨SSet.π₀.mk (X := X) ⟨fun _ => a, contMDiff_const, contMDiff_const⟩, rfl⟩
      by_cases hP : P
      · obtain ⟨x, hx⟩ := hc 1
        refine ⟨x, hx.trans (propext (iff_of_true ?_ hP))⟩
        rw [show (1 : LinearAut d).val.det = 1 from map_one LinearMap.det]
        exact one_pos
      · obtain ⟨a, ha⟩ := exists_det_neg hd
        obtain ⟨x, hx⟩ := hc a
        exact ⟨x, hx.trans (propext (iff_of_false ha.not_gt hP))⟩
  rw [Nat.card_eq_of_bijective sgn hs]
  simp

/-- The value of `r` at `U` is the value at the trivial family over `U`. -/
theorem restriction_obj (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)
    (F : SimplicialCopresheaf (FEmbDelta S d j)ᵒᵖ) (U : CartesianSpaceᵒᵖ) :
    (((FEmb.equivariantRestriction S d j).obj F).obj U).X =
      F.toEnrichedFunctor.obj (op (FEmbCart.trivialFamily S d j U.unop).obj) :=
  rfl

/-- A simplex of a hom-object acts on a representable by composition. -/
theorem act_representable {D : Type} [EnrichedCategory SSet.{0} D] {X Y Z : D}
    {n : SimplexCategoryᵒᵖ} (φ : (Y ⟶[SSet.{0}] X).obj n) (y : (X ⟶[SSet.{0}] Z).obj n) :
    (SimplicialCopresheaf.representable Z).act φ y =
      (eComp SSet.{0} Y X Z).app n
        ((φ, y) : ((Y ⟶[SSet.{0}] X) ⊗ (X ⟶[SSet.{0}] Z)).obj n) := by
  change (eComp SSet.{0} Y X Z).app n
    (((Y ⟶[SSet.{0}] X).map (𝟙 n) φ, y) : ((Y ⟶[SSet.{0}] X) ⊗ (X ⟶[SSet.{0}] Z)).obj n) = _
  rw [(Y ⟶[SSet.{0}] X).map_id]
  rfl

/-- On the presheaf that a trivial family over `V` represents, `g` moves the simplex of a map `a` of
bases and a family `h` of linear automorphisms to that of `a` and `h g⁻¹`. -/
theorem smul_linearSimplex (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)
    {U V : CartesianSpace} (a : U ⟶ V) (n : SimplexCategoryᵒᵖ)
    (g h : (smoothSingGL d).obj n) :
    (((FEmbCart.equivariantRestriction S d j).obj (SimplicialCopresheaf.representable
      (C := FEmbCartDelta S d j) (FEmbCart.trivialFamily S d j V))).obj (op U)).smul n g
        (FEmbCart.linearSimplex j a n h) = FEmbCart.linearSimplex j a n (h * g⁻¹) :=
  (act_representable (D := FEmbCartDelta S d j) _ _).trans
    ((FEmbCart.linearPoint_comp j (𝟙 U) a _ g⁻¹ h).trans
      (congrArg (FEmbCart.linearPoint j · _ (h * g⁻¹)) (Category.id_comp a)))

/-- On the presheaf that a trivial family over `W` represents, a map of bases acts by
composition. -/
theorem map_linearSimplex (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)
    {U V W : CartesianSpace} (a : U ⟶ V) (b : V ⟶ W) (n : SimplexCategoryᵒᵖ)
    (h : (smoothSingGL d).obj n) :
    (((FEmbCart.equivariantRestriction S d j).obj (SimplicialCopresheaf.representable
      (C := FEmbCartDelta S d j) (FEmbCart.trivialFamily S d j W))).map a.op).hom.app n
        (FEmbCart.linearSimplex j b n h) = FEmbCart.linearSimplex j (a ≫ b) n h :=
  (act_representable (D := FEmbCartDelta S d j) _ _).trans
    ((FEmbCart.linearPoint_comp j a b _ 1 h).trans
      (congrArg (FEmbCart.linearPoint j (a ≫ b) _) (mul_one h)))

/-- On the presheaf on `FEmb_d^Δ` that a trivial family represents, the action is the same. -/
theorem restriction_smul_linearSimplex (S : StructuredManifoldSite) (d : ℕ)
    (j : S.CartesianEmbedding) {U V : CartesianSpace} (a : U ⟶ V) (n : SimplexCategoryᵒᵖ)
    (g h : (smoothSingGL d).obj n) :
    (((FEmb.equivariantRestriction S d j).obj (SimplicialCopresheaf.representable
      (C := FEmbDelta S d j) (FEmbCart.trivialFamily S d j V).obj)).obj (op U)).smul n g
        (FEmbCart.linearSimplex j a n h) = FEmbCart.linearSimplex j a n (h * g⁻¹) :=
  smul_linearSimplex S d j a n g h

/-- The minus sign, as a family of linear automorphisms of the line. -/
def negFamily : linearFamilies 1 (ExtendedSimplex.cartesianSpace 0) :=
  ⟨fun _ => -1, contMDiff_const, contMDiff_const⟩

theorem negFamily_ne_one : negFamily ≠ 1 := by
  intro h
  have h₁ := congrArg (fun g : linearFamilies 1 (ExtendedSimplex.cartesianSpace 0) =>
    (g.1 ⟨0, trivial⟩).val (EuclideanSpace.single 0 1) 0) h
  norm_num [negFamily] at h₁

/-- On the presheaf that the trivial family of lines over a point represents, `-1` moves the
identity. -/
theorem smul_id_ne :
    let j := EmbeddedBordismSanity.manEmbedding
    let L := ExtendedSimplex.cartesianSpace 0
    (((FEmbCart.equivariantRestriction _ 1 j).obj (SimplicialCopresheaf.representable
      (C := FEmbCartDelta _ 1 j) (FEmbCart.trivialFamily _ 1 j L))).obj (op L)).smul (op ⦋0⦌)
        negFamily⁻¹ (FEmb.BarPoint.id (FEmbCart.trivialFamily _ 1 j L).obj (j.obj L)) ≠
      FEmb.BarPoint.id (FEmbCart.trivialFamily _ 1 j L).obj (j.obj L) := by
  intro j L h
  have hneg : prod.lift (j.twist (j.map (𝟙 L)) ((negFamily⁻¹)⁻¹)) prod.snd ≫ prod.fst =
      (prod.fst :
        (StructuredManifoldSite.ofMan.embedding.obj (j.fibre 1) ⨯ j.obj L) ⨯ j.obj L ⟶ _) :=
    congrArg FEmb.BarPoint.total ((act_representable (D := FEmbCartDelta _ 1 j) _ _).symm.trans h)
  rw [prod.lift_fst, inv_inv] at hneg
  refine negFamily_ne_one (j.eq_one_of_linearAction_eq_fst (L := L) ?_)
  have h1 := congrArg (fun q : (_ ⨯ j.obj L) ⨯ j.obj L ⟶ _ ⨯ j.obj L =>
    prod.lift (prod.lift prod.fst prod.snd) prod.snd ≫ q ≫ prod.fst) hneg
  simp only [CartesianEmbedding.twist, prod.lift_fst, j.comp_actOn, prod.lift_fst_assoc,
    prod.lift_snd] at h1
  rw [← Category.assoc, prod.lift_fst, prod.lift_fst] at h1
  rw [j.linearAction_eq_actOn]
  exact h1

/-- `Sing GL(d)` does not act trivially: on a representable, `-1` moves the identity. -/
theorem exists_smul_ne :
    ∃ (S : StructuredManifoldSite) (j : S.CartesianEmbedding)
      (F : SimplicialCopresheaf (FEmbCartDelta S 1 j)ᵒᵖ) (U : CartesianSpaceᵒᵖ)
      (n : SimplexCategoryᵒᵖ) (g : (smoothSingGL 1).obj n)
      (x : (((FEmbCart.equivariantRestriction S 1 j).obj F).obj U).X.obj n),
      (((FEmbCart.equivariantRestriction S 1 j).obj F).obj U).smul n g x ≠ x :=
  ⟨_, _, _, _, _, _, _, smul_id_ne⟩

/-- The action on the values of presheaves on `FEmb_d^Δ` is not trivial either. -/
theorem exists_restriction_smul_ne :
    ∃ (S : StructuredManifoldSite) (j : S.CartesianEmbedding)
      (F : SimplicialCopresheaf (FEmbDelta S 1 j)ᵒᵖ) (U : CartesianSpaceᵒᵖ)
      (n : SimplexCategoryᵒᵖ) (g : (smoothSingGL 1).obj n)
      (x : (((FEmb.equivariantRestriction S 1 j).obj F).obj U).X.obj n),
      (((FEmb.equivariantRestriction S 1 j).obj F).obj U).smul n g x ≠ x :=
  ⟨_, _, SimplicialCopresheaf.representable (C := FEmbDelta _ 1 EmbeddedBordismSanity.manEmbedding)
    (FEmbCart.trivialFamily _ 1 _ (ExtendedSimplex.cartesianSpace 0)).obj, op _, op ⦋0⦌,
    negFamily⁻¹, FEmb.BarPoint.id _ _, smul_id_ne⟩

/-- The augmentation of the Čech nerve of a good open cover is a weak equivalence, with every action
given functorially on simplicial sets. -/
theorem augmentation_mem_equivariantCechWeakEquivalences (d : ℕ)
    (T : SSet.{0} ⥤ SSetWithAction (smoothSingGL d)) (hT : T ⋙ SSetWithAction.forget = 𝟭 SSet.{0})
    {V : CartesianSpace} {R : Presieve V} (hR : R ∈ CartesianSpace.goodOpenCover.coverings V) :
    equivariantCechWeakEquivalences d
      (Functor.whiskerRight (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) T) := by
  intro Z hZ h
  have key : ∀ F : SSet.{0} ⥤ SSet.{0}, F = 𝟭 SSet.{0} → SSet.weakEquivalences (mappingSpacePrecomp
      (Functor.whiskerRight (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) F) Z) := by
    rintro F rfl
    exact h Z (𝟙 Z) (fun X => SSet.KanHomotopy.weakEquivalences_isIso ((𝟙 Z : Z ⟶ Z).app X)) hZ V R
      hR
  exact key (T ⋙ SSetWithAction.forget) hT

/-- A map from a presheaf without simplices to one with a simplex is no weak equivalence. -/
theorem notMem_equivariantCechWeakEquivalences_of_isEmpty (d : ℕ)
    {F G : CartesianSpaceᵒᵖ ⥤ SSetWithAction (smoothSingGL d)} (φ : F ⟶ G)
    (hF : ∀ U n, IsEmpty ((F.obj U).X.obj n)) {U : CartesianSpaceᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (x : (G.obj U).X.obj n) : ¬ equivariantCechWeakEquivalences d φ := by
  intro h
  let Z₀ : CartesianSpaceᵒᵖ ⥤ Type := (Functor.const _).obj PEmpty
  have hs : IsInfinitySheaf CartesianSpace.goodOpenCover (DiscretePresheaf.discFunctor Z₀) :=
    DiscretePresheaf.isInfinitySheaf_disc_of_isSheafFor _ fun V R hR y _ => by
      obtain ⟨e⟩ := V.diffeomorphic
      obtain ⟨B, f, hf, -⟩ := hR.2.1 (e.symm 0)
      exact PEmpty.elim (y f hf)
  obtain ⟨ψ, -⟩ := ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_iff _ Z₀).1
    (h _ (DiscretePresheaf.injectiveFibrations_disc Z₀) hs)).2
    { app := fun U =>
        { app := fun n => ↾fun x => (hF U n).elim x
          naturality := fun n m θ => by ext x; exact (hF U n).elim x }
      naturality := fun U U' g => by ext n x; exact (hF U n).elim x }
  exact PEmpty.elim ((ψ.app U).app n x)

/-- The augmentation of the Čech nerve of a good open cover is an flc weak equivalence on
`FEmbCart_d`. -/
theorem augmentation_mem_flcWeakEquivalences (S : StructuredManifoldSite) (d : ℕ)
    {V : S.FEmbCart d} {R : Presieve V} (hR : R ∈ (FEmbCart.goodOpenCover S d).coverings V) :
    FEmbCart.flcWeakEquivalences S d (Presheaf.cechNerveAugmentation fun i : R.uncurry => i.1.2) :=
  fun Z hZ h _ => h Z (𝟙 Z)
    (fun X => SSet.KanHomotopy.weakEquivalences_isIso ((𝟙 Z : Z ⟶ Z).app X)) hZ V R hR

/-- A map from a presheaf without simplices to one with a simplex is no flc weak equivalence on
`FEmbCart_d`. -/
theorem notMem_flcWeakEquivalences_of_isEmpty (S : StructuredManifoldSite) (d : ℕ)
    {F G : (S.FEmbCart d)ᵒᵖ ⥤ SSet.{0}} (φ : F ⟶ G) (hF : ∀ X n, IsEmpty ((F.obj X).obj n))
    {X : (S.FEmbCart d)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (x : (G.obj X).obj n) :
    ¬ FEmbCart.flcWeakEquivalences S d φ := by
  intro h
  let Z₀ : (S.FEmbCart d)ᵒᵖ ⥤ Type := (Functor.const _).obj PEmpty
  have hy : ∀ Y : S.FEmbCart d, IsEmpty (yoneda.obj Y ⟶ Z₀) := fun Y =>
    ⟨fun α => PEmpty.elim (α.app (op Y) (𝟙 Y))⟩
  have hs : IsInfinitySheaf (FEmbCart.goodOpenCover S d) (DiscretePresheaf.discFunctor Z₀) :=
    DiscretePresheaf.isInfinitySheaf_disc_of_isSheafFor _ fun V R hR y _ => by
      obtain ⟨v⟩ : Nonempty (S.reduction.obj V.obj.obj.obj.left) := not_isEmpty_iff.1
        (GeometricStructure.FlcSanity.not_hasEmptyTotal_of_trivialProjection V.property)
      obtain ⟨Y, f, hf, -⟩ := hR.1.2 v
      exact PEmpty.elim (y f hf)
  obtain ⟨ψ, -⟩ := ((DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_iff φ Z₀).1
    (h _ (DiscretePresheaf.injectiveFibrations_disc Z₀) hs fun Y Y' g _ =>
      (DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_whiskerRight_iff _ Z₀).2
        ⟨fun α => (hy Y').elim α, fun α => (hy Y).elim α⟩)).2
    { app := fun Y =>
        { app := fun n => ↾fun x => (hF Y n).elim x
          naturality := fun n m θ => by ext x; exact (hF Y n).elim x }
      naturality := fun Y Y' g => by ext n x; exact (hF Y n).elim x }
  exact PEmpty.elim ((ψ.app X).app n x)

/-- Identities are weak equivalences of equivariant presheaves. -/
theorem id_mem_equivariantCechWeakEquivalences (d : ℕ)
    (F : CartesianSpaceᵒᵖ ⥤ SSetWithAction (smoothSingGL d)) :
    equivariantCechWeakEquivalences d (𝟙 F) := by
  intro Z _ _
  have h : mappingSpacePrecomp (Functor.whiskerRight (𝟙 F) SSetWithAction.forget) Z = 𝟙 _ := by
    rw [Functor.whiskerRight_id']
    exact @eHomWhiskerRight_id SSet.{0} _ _ (CartesianSpaceᵒᵖ ⥤ SSet.{0}) _
      (Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} (J := CartesianSpaceᵒᵖ)
        (C := SSet.{0})) _ Z
  rw [h]
  intro W _
  refine ⟨fun g => ⟨g, ?_⟩, fun k k' H => ?_⟩
  · simpa only [Category.id_comp] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · simpa only [Category.id_comp] using H

/-- The representable of a map with an invertible map of bases is an flc weak equivalence on
`FEmbCart_d`. -/
theorem representable_mem_flcWeakEquivalences (S : StructuredManifoldSite) (d : ℕ)
    {X Y : S.FEmbCart d} (f : X ⟶ Y) (hf : IsIso f.hom.hom.hom.right) :
    FEmbCart.flcWeakEquivalences S d
      (Functor.whiskerRight (yoneda.map f) (Functor.const SimplexCategoryᵒᵖ)) :=
  fun _ _ _ h => h f hf

variable (S : StructuredManifoldSite) (d : ℕ) (j : S.CartesianEmbedding)

section

variable [(FEmb.deltaRestriction S d j).IsRightAdjoint]
  [((FEmb.deltaRestriction S d j).leftAdjoint ⋙
    (FEmb.deltaWeakEquivalences S d j).Q).HasLeftDerivedFunctor
      (GeometricStructure.flcWeakEquivalences S d)]
  [(FEmb.equivariantRestriction S d j ⋙
    (equivariantCechWeakEquivalences d).Q).HasRightDerivedFunctor
      (FEmb.deltaWeakEquivalences S d j)]

/-- Whatever left derived functor of the left adjoint of `ρ` and right derived functor of `r` are
chosen, their composite is `C_d`. -/
theorem equivariantTypeFunctor_iso
    (A : (GeometricStructure.flcWeakEquivalences S d).Localization ⥤
      (FEmb.deltaWeakEquivalences S d j).Localization)
    (α : (GeometricStructure.flcWeakEquivalences S d).Q ⋙ A ⟶
      (FEmb.deltaRestriction S d j).leftAdjoint ⋙ (FEmb.deltaWeakEquivalences S d j).Q)
    [A.IsLeftDerivedFunctor α (GeometricStructure.flcWeakEquivalences S d)]
    (B : (FEmb.deltaWeakEquivalences S d j).Localization ⥤
      (equivariantCechWeakEquivalences d).Localization)
    (β : FEmb.equivariantRestriction S d j ⋙ (equivariantCechWeakEquivalences d).Q ⟶
      (FEmb.deltaWeakEquivalences S d j).Q ⋙ B)
    [B.IsRightDerivedFunctor β (FEmb.deltaWeakEquivalences S d j)] :
    Nonempty (GeometricStructure.equivariantTypeFunctor S d j ≅ A ⋙ B) :=
  let W := GeometricStructure.flcWeakEquivalences S d
  let V := FEmb.deltaWeakEquivalences S d j
  let F := (FEmb.deltaRestriction S d j).leftAdjoint ⋙ V.Q
  let G := FEmb.equivariantRestriction S d j ⋙ (equivariantCechWeakEquivalences d).Q
  ⟨Functor.isoWhiskerRight (Functor.leftDerivedNatIso (F.totalLeftDerived W.Q W) A
      (F.totalLeftDerivedCounit W.Q W) α W (Iso.refl F)) _ ≪≫
    Functor.isoWhiskerLeft A (Functor.rightDerivedNatIso (G.totalRightDerived V.Q V) B
      (G.totalRightDerivedUnit V.Q V) β V (Iso.refl G))⟩

end

variable [(SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).IsRightAdjoint]
  [((SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).leftAdjoint ⋙
    (FEmbCart.deltaWeakEquivalences S d j).Q).HasLeftDerivedFunctor
      (FEmbCart.flcWeakEquivalences S d)]
  [(FEmbCart.equivariantRestriction S d j ⋙
    (equivariantCechWeakEquivalences d).Q).HasRightDerivedFunctor
      (FEmbCart.deltaWeakEquivalences S d j)]

/-- The form of `C_d` on `FEmbCart_d` is likewise the composite of any choice of the two derived
functors. -/
theorem equivariantTypeFunctorCart_iso
    (A : (FEmbCart.flcWeakEquivalences S d).Localization ⥤
      (FEmbCart.deltaWeakEquivalences S d j).Localization)
    (α : (FEmbCart.flcWeakEquivalences S d).Q ⋙ A ⟶
      (SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).leftAdjoint ⋙
        (FEmbCart.deltaWeakEquivalences S d j).Q)
    [A.IsLeftDerivedFunctor α (FEmbCart.flcWeakEquivalences S d)]
    (B : (FEmbCart.deltaWeakEquivalences S d j).Localization ⥤
      (equivariantCechWeakEquivalences d).Localization)
    (β : FEmbCart.equivariantRestriction S d j ⋙ (equivariantCechWeakEquivalences d).Q ⟶
      (FEmbCart.deltaWeakEquivalences S d j).Q ⋙ B)
    [B.IsRightDerivedFunctor β (FEmbCart.deltaWeakEquivalences S d j)] :
    Nonempty (GeometricStructure.equivariantTypeFunctorCart S d j ≅ A ⋙ B) :=
  let W := FEmbCart.flcWeakEquivalences S d
  let V := FEmbCart.deltaWeakEquivalences S d j
  let F := (SimplicialCopresheaf.restrictUnderlying (FEmbCart.toDelta S d j)).leftAdjoint ⋙ V.Q
  let G := FEmbCart.equivariantRestriction S d j ⋙ (equivariantCechWeakEquivalences d).Q
  ⟨Functor.isoWhiskerRight (Functor.leftDerivedNatIso (F.totalLeftDerived W.Q W) A
      (F.totalLeftDerivedCounit W.Q W) α W (Iso.refl F)) _ ≪≫
    Functor.isoWhiskerLeft A (Functor.rightDerivedNatIso (G.totalRightDerived V.Q V) B
      (G.totalRightDerivedUnit V.Q V) β V (Iso.refl G))⟩

end StructuredManifoldSite.EquivariantTypeSanity

end
