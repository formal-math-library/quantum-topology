import Canon.Bridge.Proofs.CGP.State.Reflect.Composite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr

/-!
# Reflections of disjoint unions, cylinders and relabellings

The union of two reflected surfaces is the reflected union, with the same points in the same order.
Through this relabelling the reflection of a disjoint union is the disjoint union of the
reflections. Reflection commutes with relabellings and sends mapping cylinders to mapping cylinders.

## Main definitions

* `Canon.DecoratedSurface.Relabelling.reflect`, `Canon.DecoratedSurface.reflectSum`.

## Main results

* `Canon.DecoratedCobordism.IsDisjointUnion.reflect`;
* `Canon.DecoratedCobordism.IsMappingCylinder.reflect`;
* `Canon.DecoratedSurface.isDiffeomorphic_reflect_identityCylinder`;
* `Canon.DecoratedCobordism.isDiffeomorphic_reflect_disjointSum`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

/-- The identity preserves two orientations that are equal. -/
lemma isOrientationPreserving_id_of_eq {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o o' : ManifoldOrientation (𝓡 2) X} (e : o = o') : IsOrientationPreserving o o' id :=
  e ▸ isOrientationPreserving_id _

namespace RelativeCohomologyOne

/-- A square of maps carries a restriction of a class to one of its pullback. -/
lemma map_eq_map_of_comm {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {A : Type} [AddCommGroup A] {s : Set X} {t : Set Y}
    {s' : Set X'} {t' : Set Y'} {j : C(X, Y)} {hj : MapsTo j s t} {a : C(X', Y')}
    (ha : MapsTo a s' t') {ρ : C(X', X)} (hρ : MapsTo ρ s' s) {σ : C(Y', Y)} {hσ : MapsTo σ t' t}
    {c : RelativeCohomologyOne X A s} {d : RelativeCohomologyOne Y A t}
    {d' : RelativeCohomologyOne Y' A t'} (e : map j hj d = c) (e' : d' = map σ hσ d)
    (h : ∀ x, σ (a x) = j (ρ x)) : map a ha d' = map ρ hρ c := by
  subst e e'
  rw [map_map, map_map]
  exact map_congr (ContinuousMap.ext h) _ _ _

end RelativeCohomologyOne

namespace DecoratedSurface

/-- A relabelling of two surfaces is one of their reflections. -/
@[reducible]
def Relabelling.reflect {S T : DecoratedSurface r} (L : Relabelling S T) :
    Relabelling S.reflect T.reflect where
  toDiffeomorph := L.toDiffeomorph
  preserves := isOrientationPreserving_neg_neg_iff.2 L.preserves
  pointEquiv := L.pointEquiv
  range_basePoint := L.range_basePoint
  point_eq := L.point_eq
  sign_eq p := congrArg (!·) (L.sign_eq p)
  colour_eq := L.colour_eq
  omega_eq := L.omega_eq
  lagrangian_eq := L.lagrangian_eq

variable (S T : DecoratedSurface r)

/-- Two reflected surfaces side by side have the points of the two surfaces. -/
lemma sumPoint_reflect (i : Fin (S.numPoints + T.numPoints)) :
    S.reflect.sumPoint T.reflect i = S.sumPoint T i := by
  unfold sumPoint
  rcases finSumFinEquiv.symm i with a | b <;> rfl

/-- The splitting of a punctured union does not move the points. -/
lemma map_val_puncturedSplit (q : ↥(range fun i ↦ (S.sumPoint T i).proj)ᶜ) :
    Sum.map Subtype.val Subtype.val (S.puncturedSplit T q) = q.1 := by
  rcases q with ⟨x | x, h⟩ <;> rfl

/-- The union of two reflected surfaces is the reflected union. -/
def reflectSum : Relabelling (S.reflect.disjointUnion T.reflect) (S.disjointUnion T).reflect where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := by
    have e : (S.reflect.disjointUnion T.reflect).surface.orientation =
        (S.disjointUnion T).reflect.surface.orientation :=
      (ManifoldOrientation.neg_sum S.surface.orientation T.surface.orientation).symm
    exact isOrientationPreserving_id_of_eq e
  pointEquiv := Equiv.refl _
  range_basePoint := image_id _
  point_eq p := by
    show S.sumPoint T p = ⟨(S.reflect.sumPoint T.reflect p).proj,
      differential (𝓡 2) (𝓡 2) id (S.reflect.sumPoint T.reflect p).proj
        (S.reflect.sumPoint T.reflect p).2⟩
    refine (S.sumPoint_reflect T p).symm.trans (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    exact (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _).symm
  sign_eq p := by
    show (!Sum.elim S.sign T.sign (finSumFinEquiv.symm p)) =
      Sum.elim (fun i ↦ !S.sign i) (fun i ↦ !T.sign i) (finSumFinEquiv.symm p)
    rcases finSumFinEquiv.symm p with a | a <;> rfl
  colour_eq _ := rfl
  omega_eq g h hg := by
    show RelativeCohomologyOne.map g h (S.reflect.sumOmega T.reflect) = S.sumOmega T
    refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun y ↦ ?_) _ _ _
    refine Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
      ((S.reflect.map_val_puncturedSplit T.reflect (g y)).trans
        ((hg y).trans (S.map_val_puncturedSplit T y).symm))
  lagrangian_eq := by
    have hid : RealFirstCohomology.map (ContinuousMap.id (S.disjointUnion T).surface.carrier) =
        LinearMap.id :=
      LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ congrArg u (singularHomologyMap_id a)
    exact ((congrArg (fun F ↦ Submodule.comap F (S.disjointUnion T).lagrangian) hid).trans
      (Submodule.comap_id _)).symm

end DecoratedSurface

namespace DecoratedCobordism

open DecoratedSurface

variable {S T U S' T' : DecoratedSurface r}

/-- Reflection commutes with relabelling the outgoing surface. -/
theorem isDiffeomorphic_reflect_relabel (M : DecoratedCobordism S T) (L : Relabelling T U) :
    (M.relabel L).reflect.IsDiffeomorphic (M.reflect.relabel L.reflect) := by
  have hb : (M.reflect.relabel L.reflect).basePoints = (M.relabel L).basePoints :=
    (postcomp_basePoints M.reflect.bordism L.reflect).trans
      (M.basePoints_bordism_reflect.trans (postcomp_basePoints M.bordism L).symm)
  have h : MapsTo (ContinuousMap.id (M.relabel L).reflect.Complement)
      (Subtype.val ⁻¹' (M.relabel L).reflect.basePoints)
      (Subtype.val ⁻¹' (M.reflect.relabel L.reflect).basePoints) :=
    fun _ hp ↦ hb.superset ((M.relabel L).mem_basePoints_reflect.1 hp)
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.turnAround.isCarriedBy_id, ContinuousMap.id _, h, fun _ ↦ rfl, ?_⟩
  have hs : MapsTo (ContinuousMap.id M.reflect.Complement)
      (Subtype.val ⁻¹' (M.relabel L).reflect.basePoints)
      (Subtype.val ⁻¹' M.reflect.basePoints) := fun _ hp ↦ M.mem_basePoints_reflect.2
    ((postcomp_basePoints M.bordism L).subset ((M.relabel L).mem_basePoints_reflect.1 hp))
  have ht : MapsTo (ContinuousMap.id M.Complement) (Subtype.val ⁻¹' (M.relabel L).basePoints)
      (Subtype.val ⁻¹' M.basePoints) := fun _ hp ↦ (postcomp_basePoints M.bordism L).subset hp
  have hφ : MapsTo M.reflectComplement (Subtype.val ⁻¹' (M.relabel L).reflect.basePoints)
      (Subtype.val ⁻¹' (M.relabel L).basePoints) :=
    fun _ hp ↦ (M.relabel L).mem_basePoints_reflect.1 hp
  have e : RelativeCohomologyOne.map M.reflectComplement M.mapsTo_reflectComplement M.omega =
      M.reflect.omega := rfl
  refine Eq.trans ?_ (RelativeCohomologyOne.map_map_id e hφ ht hs).symm
  exact RelativeCohomologyOne.map_map _ _ _ _ _

/-- Reflection commutes with relabelling the incoming surface. -/
theorem isDiffeomorphic_reflect_relabelIn (M : DecoratedCobordism T U) (L : Relabelling S T) :
    (M.relabelIn L).reflect.IsDiffeomorphic (M.reflect.relabelIn L.reflect) := by
  have hb : (M.reflect.relabelIn L.reflect).basePoints = (M.relabelIn L).basePoints :=
    (precomp_basePoints M.reflect.bordism L.reflect).trans
      (M.basePoints_bordism_reflect.trans (precomp_basePoints M.bordism L).symm)
  have h : MapsTo (ContinuousMap.id (M.relabelIn L).reflect.Complement)
      (Subtype.val ⁻¹' (M.relabelIn L).reflect.basePoints)
      (Subtype.val ⁻¹' (M.reflect.relabelIn L.reflect).basePoints) :=
    fun _ hp ↦ hb.superset ((M.relabelIn L).mem_basePoints_reflect.1 hp)
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.turnAround.isCarriedBy_id, ContinuousMap.id _, h, fun _ ↦ rfl, ?_⟩
  have hs : MapsTo (ContinuousMap.id M.reflect.Complement)
      (Subtype.val ⁻¹' (M.relabelIn L).reflect.basePoints)
      (Subtype.val ⁻¹' M.reflect.basePoints) := fun _ hp ↦ M.mem_basePoints_reflect.2
    ((precomp_basePoints M.bordism L).subset ((M.relabelIn L).mem_basePoints_reflect.1 hp))
  have ht : MapsTo (ContinuousMap.id M.Complement) (Subtype.val ⁻¹' (M.relabelIn L).basePoints)
      (Subtype.val ⁻¹' M.basePoints) := fun _ hp ↦ (precomp_basePoints M.bordism L).subset hp
  have hφ : MapsTo M.reflectComplement (Subtype.val ⁻¹' (M.relabelIn L).reflect.basePoints)
      (Subtype.val ⁻¹' (M.relabelIn L).basePoints) :=
    fun _ hp ↦ (M.relabelIn L).mem_basePoints_reflect.1 hp
  have e : RelativeCohomologyOne.map M.reflectComplement M.mapsTo_reflectComplement M.omega =
      M.reflect.omega := rfl
  refine Eq.trans ?_ (RelativeCohomologyOne.map_map_id e hφ ht hs).symm
  exact RelativeCohomologyOne.map_map _ _ _ _ _

/-- Relabelling both surfaces and back. -/
theorem isDiffeomorphic_relabel_relabelIn_symm (M : DecoratedCobordism S T)
    (L : Relabelling S' S) (L' : Relabelling T T') :
    M.IsDiffeomorphic ((((M.relabelIn L).relabel L').relabelIn L.symm).relabel L'.symm) := by
  have hb : ((((M.relabelIn L).relabel L').relabelIn L.symm).relabel L'.symm).basePoints =
      M.basePoints :=
    (postcomp_basePoints (((M.relabelIn L).relabel L').relabelIn L.symm).bordism L'.symm).trans
      ((precomp_basePoints ((M.relabelIn L).relabel L').bordism L.symm).trans
        ((postcomp_basePoints (M.relabelIn L).bordism L').trans
          (precomp_basePoints M.bordism L)))
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun x ↦ congrArg M.bordism.inFace (L.toDiffeomorph.apply_symm_apply x).symm,
    fun y ↦ congrArg M.bordism.outFace (L'.toDiffeomorph.symm_apply_apply y).symm,
    M.graph.isCarriedBy_id, ContinuousMap.id _, fun _ hp ↦ hb.superset hp, fun _ ↦ rfl, ?_⟩
  exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
        ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_id _))))

/-- The base points after relabelling both surfaces. -/
lemma basePoints_relabel_relabelIn (M : DecoratedCobordism S T) (L : Relabelling S' S)
    (L' : Relabelling T T') : ((M.relabelIn L).relabel L').basePoints = M.basePoints :=
  (postcomp_basePoints (M.relabelIn L).bordism L').trans (precomp_basePoints M.bordism L)

/-- The class after relabelling both surfaces. -/
lemma omega_relabel_relabelIn (M : DecoratedCobordism S T) (L : Relabelling S' S)
    (L' : Relabelling T T') : ((M.relabelIn L).relabel L').omega =
      RelativeCohomologyOne.map (ContinuousMap.id M.Complement)
        (fun _ hp ↦ (basePoints_relabel_relabelIn M L L').subset hp) M.omega :=
  RelativeCohomologyOne.map_map _ _ _ _ _

/-- A part of a cobordism stays a part after reflecting, and relabelling the whole. -/
lemma exists_restriction_reflect {M : DecoratedCobordism S T} {P Q P' Q' : DecoratedSurface r}
    {K : DecoratedCobordism P Q} (L : Relabelling P' P.reflect) (L' : Relabelling Q.reflect Q')
    (j : C(M.Complement, K.Complement))
    (hj : MapsTo j (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' K.basePoints))
    (e : RelativeCohomologyOne.map j hj K.omega = M.omega) :
    ∃ (j' : C(M.reflect.Complement, ((K.reflect.relabelIn L).relabel L').Complement))
      (h' : MapsTo j' (Subtype.val ⁻¹' M.reflect.basePoints)
        (Subtype.val ⁻¹' ((K.reflect.relabelIn L).relabel L').basePoints)),
      (∀ p, (j' p).1 = (j (M.reflectComplement p)).1) ∧
        RelativeCohomologyOne.map j' h' ((K.reflect.relabelIn L).relabel L').omega =
          M.reflect.omega := by
  have hr : MapsTo K.reflectComplement
      (Subtype.val ⁻¹' ((K.reflect.relabelIn L).relabel L').basePoints)
      (Subtype.val ⁻¹' K.basePoints) :=
    fun _ hp ↦ K.mem_basePoints_reflect.1 ((basePoints_relabel_relabelIn K.reflect L L').subset hp)
  have hK' : ((K.reflect.relabelIn L).relabel L').omega =
      RelativeCohomologyOne.map K.reflectComplement hr K.omega :=
    (omega_relabel_relabelIn K.reflect L L').trans (RelativeCohomologyOne.map_map _ _ _ _ _)
  have h' : MapsTo (K.complementReflect.comp (j.comp M.reflectComplement))
      (Subtype.val ⁻¹' M.reflect.basePoints)
      (Subtype.val ⁻¹' ((K.reflect.relabelIn L).relabel L').basePoints) :=
    fun _ hp ↦ (basePoints_relabel_relabelIn K.reflect L L').superset
      (K.mapsTo_complementReflect (hj (M.mapsTo_reflectComplement hp)))
  exact ⟨K.complementReflect.comp (j.comp M.reflectComplement), h',
    fun _ ↦ K.coe_complementReflect _,
    RelativeCohomologyOne.map_eq_map_of_comm h' M.mapsTo_reflectComplement e hK'
      fun p ↦ Subtype.ext ((K.coe_reflectComplement _).trans (K.coe_complementReflect _))⟩

/-- The reflection of a disjoint union, between the unions of the reflected surfaces, is the
disjoint union of the reflections. -/
theorem IsDisjointUnion.reflect {M : DecoratedCobordism S T} {N : DecoratedCobordism S' T'}
    {K : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T')}
    (h : IsDisjointUnion M N K) :
    IsDisjointUnion M.reflect N.reflect
      ((K.reflect.relabelIn (reflectSum S S')).relabel (reflectSum T T').symm) := by
  obtain ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ := h
  obtain ⟨j', hj', hjv', hjω'⟩ :=
    exists_restriction_reflect (reflectSum S S') (reflectSum T T').symm j hj hjω
  obtain ⟨k', hk', hkv', hkω'⟩ :=
    exists_restriction_reflect (reflectSum S S') (reflectSum T T').symm k hk hkω
  refine ⟨?_, φ, ?_, hin, hout, ?_, ?_, ?_,
    ⟨j', hj', fun p ↦ (congrArg φ (hjv' p)).trans
      ((hjv _).trans (congrArg Sum.inl (M.coe_reflectComplement p))), hjω'⟩,
    k', hk', fun p ↦ (congrArg φ (hkv' p)).trans
      ((hkv _).trans (congrArg Sum.inr (N.coe_reflectComplement p))), hkω'⟩
  · show -K.weight = -M.weight + -N.weight
    rw [hw, neg_add]
  · show IsOrientationPreserving (-K.bordism.orientation)
      ((-M.bordism.orientation).sum (-N.bordism.orientation)) φ
    rw [← ManifoldOrientation.neg_sum]
    exact isOrientationPreserving_neg_neg_iff.2 hφ
  · show φ '' K.graph.turnAround.image = _
    rw [EmbeddedRibbonGraph.image_turnAround, himg]
    exact congrArg₂ (· ∪ ·) (congrArg _ M.graph.image_turnAround.symm)
      (congrArg _ N.graph.image_turnAround.symm)
  · show K.graph.turnAround.couponsAlong φ =
      M.graph.turnAround.couponsAlong (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) ∪
        N.graph.turnAround.couponsAlong (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier)
    simp only [EmbeddedRibbonGraph.couponsAlong_turnAround]
    exact (congrArg _ hcp).trans (image_union _ _ _)
  · show K.graph.turnAround.strandsAlong (collarModel 2) φ univ =
      M.graph.turnAround.strandsAlong (collarModel 2)
          (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) univ ∪
        N.graph.turnAround.strandsAlong (collarModel 2)
          (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier) univ
    simp only [EmbeddedRibbonGraph.strandsAlong_turnAround]
    exact (congrArg _ hst).trans (image_union _ _ _)

/-- The reflection of a disjoint sum is the disjoint sum of the reflections, relabelled. -/
theorem isDiffeomorphic_reflect_disjointSum (M : DecoratedCobordism S T)
    (N : DecoratedCobordism S' T') :
    (M.disjointSum N).reflect.IsDiffeomorphic
      (((M.reflect.disjointSum N.reflect).relabelIn (reflectSum S S').symm).relabel
        (reflectSum T T')) := by
  have h := (M.isDisjointUnion_disjointSum N).reflect.isDiffeomorphic_disjointSum
  refine (isDiffeomorphic_relabel_relabelIn_symm (M.disjointSum N).reflect (reflectSum S S')
    (reflectSum T T').symm).trans ?_
  exact (h.relabelIn (reflectSum S S').symm).relabel (reflectSum T T')

/-- The reflection of a mapping cylinder is a mapping cylinder. -/
theorem IsMappingCylinder.reflect {M : DecoratedCobordism S T}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hf : IsOrientationPreserving S.surface.orientation T.surface.orientation f}
    (h : M.IsMappingCylinder f hf) :
    M.reflect.IsMappingCylinder (S := S.reflect) (T := T.reflect) f
      (isOrientationPreserving_neg_neg_iff.2 hf) := by
  obtain ⟨⟨hp, hd, hb, ho⟩, ψ, ⟨hw, hl, hcn, hψ, hin, hout, himg, hband⟩, π, hπ, hπv, hom⟩ := h
  refine ⟨⟨hp, fun p ↦ ?_, hb, ho⟩, ψ, ⟨?_, hl, hcn, ?_, hin, hout, ?_, ?_⟩,
    π.comp M.reflectComplement, hπ.comp M.mapsTo_reflectComplement,
    fun p ↦ (hπv _).trans (congrArg (fun q ↦ (ψ q).1) (M.coe_reflectComplement p)), ?_⟩
  · obtain ⟨q, h₁, h₂, h₃⟩ := hd p
    exact ⟨q, h₁, congrArg (!·) h₂, h₃⟩
  · show -M.weight = 0
    rw [hw, neg_zero]
  · show IsOrientationPreserving (-M.bordism.orientation)
      S.surface.reverse.cylinderOrientation ψ
    rw [show S.surface.reverse.cylinderOrientation = -S.surface.cylinderOrientation from
      ManifoldOrientation.ext (funext fun p ↦ prodOrientation_neg_left _ _)]
    exact isOrientationPreserving_neg_neg_iff.2 hψ
  · show ψ '' M.graph.turnAround.image = _
    rw [EmbeddedRibbonGraph.image_turnAround]
    exact himg
  · intro e t ht p hpe
    obtain ⟨c, hc, hs⟩ := M.graph.strand_turnAround e
    obtain ⟨h₁, h₂, -⟩ := hs t ht
    obtain ⟨a, ha, hv⟩ := hband e (c - t) (hc ht) p
      ((congrArg (fun z ↦ (ψ z).1) h₁).symm.trans hpe)
    refine ⟨a, ha, ?_⟩
    show differential (collarModel 2) (collarModel 2) ψ (M.graph.turnAround.curve e t)
      (M.graph.turnAround.band e t).2 = _
    rw [h₁]
    refine (congrArg _ h₂).trans ((map_neg (differential (collarModel 2) (collarModel 2) ψ
      (M.graph.curve e (c - t))) _).trans ((congrArg Neg.neg hv).trans ?_))
    refine (smul_neg a _).symm.trans (congrArg (a • ·) (Prod.ext ?_ neg_zero))
    show -((if S.sign p then (1 : ℝ) else -1) • ((S.point p).2 : EuclideanSpace ℝ (Fin 2))) =
      (if (!S.sign p) then (1 : ℝ) else -1) • ((S.point p).2 : EuclideanSpace ℝ (Fin 2))
    cases S.sign p <;> simp
  · show RelativeCohomologyOne.map M.reflectComplement M.mapsTo_reflectComplement M.omega = _
    rw [hom]
    exact RelativeCohomologyOne.map_map _ _ _ _ _

/-- The reflection of an identity is an identity. -/
theorem IsIdentity.reflect {I : DecoratedCobordism S S} (h : I.IsIdentity) :
    I.reflect.IsIdentity :=
  IsMappingCylinder.reflect h

end DecoratedCobordism

/-- The reflection of the identity cylinder is the one of the reflected surface. -/
theorem DecoratedSurface.isDiffeomorphic_reflect_identityCylinder (S : DecoratedSurface r) :
    S.identityCylinder.reflect.IsDiffeomorphic S.reflect.identityCylinder :=
  DecoratedCobordism.IsMappingCylinder.isDiffeomorphic
    (DecoratedCobordism.IsIdentity.reflect S.isIdentity_identityCylinder)
    S.reflect.isIdentity_identityCylinder

end Canon

end
