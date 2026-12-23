/-
Tests for first-order deformations of a point of a stack.
-/
import Canon.ClassicalLanglands.Deformation
import Canon.Lemmas.ClassicalLanglands.ArrowCartesian
import Canon.Lemmas.ClassicalLanglands.LineSectionStack

/-!
# Tests for first-order deformations

* At the origin of the quotient prestack of the affine line by the multiplicative group the
  deformations over `k ⊕ M` are classified by `M`, pull back by the linear map, the trivial ones
  are those of class zero, and the infinitesimal automorphisms of that one form the group `M`.
* In a fibred category every object over `Spec k` has a trivial deformation, which is unique up to
  a unique isomorphism and is the pullback of every deformation along zero.
* In the category of schemes over a base scheme deformations restrict, pull back and split by
  cartesian squares.
* A point of a scheme has no infinitesimal automorphisms, and an object that does not lie over
  `Spec k` has no deformations.
-/

noncomputable section

universe w v u

namespace ClassicalLanglands.DeformationTests

open CategoryTheory AlgebraicGeometry TrivSqZeroExt LineSection

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsCentralScalar k M]

/-- The map from the origin to a tangent vector is cartesian. -/
theorem isStronglyCartesian_toTangent (m : M) :
    (projection k).IsStronglyCartesian (closedPoint k M) (toTangent (k := k) m) :=
  have : (projection k).IsFiberedInGroupoids := isFiberedInGroupoids_projection
  have := isHomLift_toTangent (k := k) m
  inferInstance

/-- A map over the closed point that keeps the framing has scalar part one. -/
theorem fst_eq_one_of_pull {x : TrivSqZeroExt k M} {y : (functions (thickPoint k M))}
    (hxy : thickScalar x = y) (h : pull (closedPoint k M) y = 1) : x.fst = 1 := by
  rw [← hxy, pull_closedPoint] at h
  exact scalar.injective (h.trans (map_one _).symm)

/-- Two of the deformations are isomorphic only if they are given by one tangent vector. -/
theorem isIsomorphic_tangent_iff (m m' : M) :
    Deformation.IsIsomorphic
        (⟨tangent m, toTangent m, isStronglyCartesian_toTangent m⟩ : Deformation M (projection k) (origin k))
        ⟨tangent m', toTangent m', isStronglyCartesian_toTangent m'⟩ ↔ m = m' := by
  refine ⟨?_, fun h => h ▸ Deformation.isIsomorphic_equivalence.refl _⟩
  rintro ⟨e, he, hc⟩
  have hmap : e.hom.map = 𝟙 _ := map_eq_of_isHomLift he
  obtain ⟨x, hx⟩ := thickScalar.surjective (e.hom.unit : functions (thickPoint k M))
  have hu := congrArg (fun φ : Hom _ _ => (φ.unit : functions (point k))) hc
  have h1 : x.fst = 1 := fst_eq_one_of_pull hx (by simpa [comp_unit, toTangent] using hu)
  have h2 := e.hom.pull_sec
  rw [hmap, pull_id_apply, ← hx, ← map_mul] at h2
  have h3 := congrArg snd (thickScalar.injective h2)
  simpa [h1] using h3.symm

/-- Every deformation of the origin is isomorphic to one given by a tangent vector. -/
theorem exists_isIsomorphic_tangent (d : Deformation M (projection k) (origin k)) :
    ∃ m : M, d.IsIsomorphic ⟨tangent m, toTangent m, isStronglyCartesian_toTangent m⟩ := by
  obtain ⟨⟨T, s⟩, φ, hφc⟩ := d
  have hφ := hφc.toIsHomLift
  obtain rfl : T = thickPoint k M := IsHomLift.codomain_eq (projection k) (squareZeroPoint k M) φ
  have hmap : φ.map = closedPoint k M := map_eq_of_isHomLift hφ
  obtain ⟨x, rfl⟩ := thickScalar.surjective s
  obtain ⟨c, hc⟩ := scalar.surjective (φ.unit : functions (point k))
  have hx : x.fst = 0 := by
    have h := φ.pull_sec
    rw [hmap, pull_closedPoint, mul_zero] at h
    exact scalar.injective (h.trans (map_zero _).symm)
  have hc0 : c ≠ 0 := by
    have h := φ.unit.isUnit.map scalar.symm
    rw [← hc, RingEquiv.symm_apply_apply] at h
    exact h.ne_zero
  let w : (functions (thickPoint k M))ˣ :=
    thickUnit (Units.map (inlHom k M).toMonoidHom (Units.mk0 c hc0)⁻¹)
  have key : thickScalar (inr (c⁻¹ • x.snd) : TrivSqZeroExt k M) = w * thickScalar x := ?_
  refine ⟨c⁻¹ • x.snd, isoOfUnit w key, isHomLift_map (isoOfUnit w key).hom, ?_⟩
  · refine Hom.ext ((Category.comp_id _).trans hmap) (Units.ext ?_)
    change pull φ.map (w : functions (thickPoint k M)) * (φ.unit : functions (point k)) = 1
    rw [hmap, coe_thickUnit, pull_closedPoint, ← hc, ← map_mul]
    simp [hc0]
  · rw [coe_thickUnit, ← map_mul]
    refine congrArg thickScalar (TrivSqZeroExt.ext ?_ ?_) <;> simp [hx]

/-- The classes of deformations of the origin are the vectors of `M`. -/
theorem bijective_class_tangent :
    Function.Bijective fun m : M => Deformation.class
      (⟨tangent m, toTangent m, isStronglyCartesian_toTangent m⟩ :
        Deformation M (projection k) (origin k)) := by
  refine ⟨fun m m' h => (isIsomorphic_tangent_iff m m').1 (_root_.Quotient.exact h), ?_⟩
  rintro ⟨d⟩
  obtain ⟨m, hm⟩ := exists_isIsomorphic_tangent d
  exact ⟨m, _root_.Quotient.sound (Deformation.isIsomorphic_equivalence.symm hm)⟩

section Pullback

variable {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- Along a linear map the vector of a deformation goes to its image. -/
theorem isPullback_tangent_iff (f : M →ₗ[k] N) (m : M) (n : N) :
    Deformation.IsPullback
        (⟨tangent n, toTangent n, isStronglyCartesian_toTangent n⟩ : Deformation N (projection k) (origin k))
        f ⟨tangent m, toTangent m, isStronglyCartesian_toTangent m⟩ ↔ n = f m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hc⟩
    have hmap : φ.map = thickMap k f := map_eq_of_isHomLift hφ.toIsHomLift
    obtain ⟨x, hx⟩ := thickScalar.surjective (φ.unit : functions (thickPoint k N))
    have hu := congrArg (fun ψ : Hom _ _ => (ψ.unit : functions (point k))) hc
    have h1 : x.fst = 1 := fst_eq_one_of_pull hx (by simpa [comp_unit, toTangent] using hu)
    have h2 := φ.pull_sec
    rw [hmap, pull_thickMap, ← hx, ← map_mul] at h2
    have h3 := congrArg snd (thickScalar.injective h2)
    simpa [h1] using h3.symm
  · rintro rfl
    let φ : tangent (k := k) (f m) ⟶ tangent (k := k) m :=
      ⟨thickMap k f, 1, by simp [pull_thickMap]⟩
    have : (projection k).IsFiberedInGroupoids := isFiberedInGroupoids_projection
    have := isHomLift_map φ
    exact ⟨φ, Functor.isStronglyCartesian_of_isFiberedInGroupoids _ φ.map φ,
      Hom.ext (closedPoint_thickMap f) (Units.ext (by
        change pull (closedPoint k N) 1 * 1 = 1
        simp))⟩

end Pullback

/-- The deformation given by the zero vector is trivial. -/
theorem exists_trivialDeformation_tangent_zero :
    ∃ t : TrivialDeformation M (projection k) (origin k),
      t.toDeformation = ⟨tangent 0, toTangent 0, isStronglyCartesian_toTangent 0⟩ :=
  have : (projection k).IsFiberedInGroupoids := isFiberedInGroupoids_projection
  have := isHomLift_ofTangentZero (k := k) (M := M)
  ⟨{ obj := tangent 0, incl := toTangent 0, isStronglyCartesian := isStronglyCartesian_toTangent 0,
     retraction := ofTangentZero,
     retraction_isStronglyCartesian :=
       Functor.isStronglyCartesian_of_isFiberedInGroupoids _ (contraction k M) ofTangentZero,
     incl_retraction := toTangent_ofTangentZero }, rfl⟩

/-- A trivial deformation of the origin has class zero. -/
theorem isIsomorphic_tangent_zero_of_trivial
    (t : TrivialDeformation M (projection k) (origin k)) :
    t.toDeformation.IsIsomorphic ⟨tangent 0, toTangent 0, isStronglyCartesian_toTangent 0⟩ := by
  obtain ⟨m, e, he, hc⟩ := exists_isIsomorphic_tangent t.toDeformation
  have h := (e.inv ≫ t.retraction).pull_sec
  simp only [map_zero] at h
  have h' : thickScalar (inr m : TrivSqZeroExt k M) = 0 :=
    (Units.mul_right_eq_zero _).1 h.symm
  obtain rfl : m = 0 := inr_injective ((thickScalar.injective (h'.trans (map_zero _).symm)).trans
    (inr_zero k).symm)
  exact ⟨e, he, hc⟩

section Trivial

variable {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} {P : 𝒳}

/-- Trivial deformations of one object are isomorphic by exactly one isomorphism that commutes
with the maps from `P` and the maps back. -/
theorem existsUnique_iso_of_trivialDeformation (t t' : TrivialDeformation M p P) :
    ∃! e : t.obj ≅ t'.obj, p.IsHomLift (𝟙 (squareZeroBase k M)) e.hom ∧
      t.incl ≫ e.hom = t'.incl ∧ e.hom ≫ t'.retraction = t.retraction := by
  have := t.retraction_isStronglyCartesian
  have := t'.retraction_isStronglyCartesian
  have := t.isHomLift
  have := t'.isHomLift
  let e := Functor.IsCartesian.domainUniqueUpToIso p (squareZeroToPoint k M) t'.retraction
    t.retraction
  have he : e.hom ≫ t'.retraction = t.retraction :=
    Functor.IsCartesian.fac p (squareZeroToPoint k M) t'.retraction t.retraction
  refine ⟨e, ⟨inferInstance, ?_, he⟩, fun e' h => Iso.ext ?_⟩
  · refine Functor.IsStronglyCartesian.ext p (squareZeroToPoint k M) t'.retraction
      (squareZeroPoint k M) ?_
    rw [Category.assoc, he, t.incl_retraction, t'.incl_retraction]
  · have := h.1
    exact Functor.IsCartesian.ext p (squareZeroToPoint k M) t'.retraction _ _ (h.2.2.trans he.symm)

/-- In a fibred category every object over `Spec k` has a trivial deformation. -/
theorem nonempty_trivialDeformation [p.IsFibered] (hP : p.obj P = pointBase k) :
    Nonempty (TrivialDeformation M p P) := by
  obtain ⟨Q, r, hr⟩ := IsPreFibered.exists_isCartesian p hP (squareZeroToPoint k M)
  have h : squareZeroPoint k M ≫ squareZeroToPoint k M = 𝟙 _ := Over.mkIdTerminal.hom_ext _ _
  have : p.IsHomLift (𝟙 (pointBase k)) (𝟙 P) := IsHomLift.id hP
  let i := Functor.IsStronglyCartesian.map p (squareZeroToPoint k M) r h.symm (𝟙 P)
  have hi : i ≫ r = 𝟙 P := Functor.IsStronglyCartesian.fac p (squareZeroToPoint k M) r h.symm (𝟙 P)
  have : p.IsStronglyCartesian (squareZeroPoint k M ≫ squareZeroToPoint k M) (i ≫ r) := by
    rw [h, hi]
    infer_instance
  exact ⟨{ obj := Q, incl := i,
           isStronglyCartesian := Functor.IsStronglyCartesian.of_comp p (ψ := r)
             (g := squareZeroToPoint k M),
           retraction := r, retraction_isStronglyCartesian := inferInstance,
           incl_retraction := hi }⟩

/-- Along the zero map every deformation pulls back to the trivial one. -/
theorem isPullback_zero {N : Type u} [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N]
    [IsCentralScalar k N] (t : TrivialDeformation N p P) (d : Deformation M p P) :
    t.toDeformation.IsPullback (0 : M →ₗ[k] N) d := by
  have := t.retraction_isStronglyCartesian
  have := d.isStronglyCartesian
  have h : squareZeroMap k (0 : M →ₗ[k] N) = squareZeroToPoint k N ≫ squareZeroPoint k M := by
    refine Over.OverMorphism.ext ?_
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  refine ⟨t.retraction ≫ d.incl, ?_, ?_⟩
  · rw [h]
    infer_instance
  · rw [← Category.assoc, t.incl_retraction, Category.id_comp]

end Trivial

/-- An automorphism of the trivial deformation is infinitesimal when its scalar part is one. -/
theorem mem_infinitesimalAut_iff (w : (TrivSqZeroExt k M)ˣ) :
    (scaleTangentZero w : Aut (tangent (k := k) (0 : M))) ∈ Deformation.infinitesimalAut
        (⟨tangent 0, toTangent 0, isStronglyCartesian_toTangent 0⟩ : Deformation M (projection k) (origin k))
      ↔ (w : TrivSqZeroExt k M).fst = 1 := by
  refine ⟨fun h => ?_, fun h => ⟨isHomLift_map (scaleTangentZero w).hom, ?_⟩⟩
  · have hu := congrArg (fun φ : Hom _ _ => (φ.unit : functions (point k))) h.2
    change pull (closedPoint k M) (thickScalar (w : TrivSqZeroExt k M)) * 1 = 1 at hu
    exact fst_eq_one_of_pull rfl ((mul_one _).symm.trans hu)
  · refine Hom.ext (Category.comp_id _) (Units.ext ?_)
    change pull (closedPoint k M) (thickScalar (w : TrivSqZeroExt k M)) * 1 = 1
    simp [pull_closedPoint, h]

/-- The invertible element `1 + a`. -/
def oneAdd (a : M) : (TrivSqZeroExt k M)ˣ where
  val := 1 + inr a
  inv := 1 + inr (-a)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The infinitesimal automorphisms of the trivial deformation form the group `M`. -/
theorem nonempty_mulEquiv_infinitesimalAut :
    Nonempty (Multiplicative M ≃* Deformation.infinitesimalAut
      (⟨tangent 0, toTangent 0, isStronglyCartesian_toTangent 0⟩ :
        Deformation M (projection k) (origin k))) := by
  let F : Multiplicative M →* Deformation.infinitesimalAut
      (⟨tangent 0, toTangent 0, isStronglyCartesian_toTangent 0⟩ :
        Deformation M (projection k) (origin k)) :=
    MonoidHom.mk' (fun a => ⟨scaleTangentZero (oneAdd a.toAdd),
      (mem_infinitesimalAut_iff _).2 (by simp [oneAdd])⟩) fun a b => by
      refine Subtype.ext (Iso.ext (Hom.ext (Category.comp_id _).symm (Units.ext ?_)))
      change thickScalar _ = pull (𝟙 _) (thickScalar _) * thickScalar _
      rw [pull_id_apply, ← map_mul]
      congr 1
      ext <;> simp [oneAdd, add_comm]
  refine ⟨MulEquiv.ofBijective F ⟨fun a b h => ?_, fun σ => ?_⟩⟩
  · have h' := congrArg (fun σ : Deformation.infinitesimalAut _ =>
      ((σ : Aut (tangent (k := k) (0 : M))).hom.unit : functions (thickPoint k M))) h
    simpa [F, oneAdd, scaleTangentZero, isoOfUnit] using congrArg snd (thickScalar.injective h')
  · obtain ⟨σ, hσ, hc⟩ := σ
    obtain ⟨x, hx⟩ := thickScalar.surjective (σ.hom.unit : functions (thickPoint k M))
    have hu := congrArg (fun φ : Hom _ _ => (φ.unit : functions (point k))) hc
    have h1 : x.fst = 1 := fst_eq_one_of_pull hx (by simpa [comp_unit, toTangent] using hu)
    refine ⟨Multiplicative.ofAdd x.snd, Subtype.ext (Iso.ext (Hom.ext
      (map_eq_of_isHomLift hσ).symm (Units.ext ?_)))⟩
    change thickScalar _ = _
    rw [← hx]
    congr 1
    ext <;> simp [oneAdd, h1]

/-- The example is a category fibred in groupoids. -/
theorem isFiberedInGroupoids_lineSection : (projection k).IsFiberedInGroupoids :=
  isFiberedInGroupoids_projection

/-- Only objects over `Spec k` are deformed: the scheme `Spec k[ε]` itself has no deformation
over the dual numbers. -/
theorem isEmpty_deformation_squareZeroBase :
    IsEmpty (Deformation k (𝟭 (Over (Spec (CommRingCat.of k)))) (squareZeroBase k k)) := by
  refine ⟨fun d => ?_⟩
  have := d.isHomLift
  have h : squareZeroBase k k = pointBase k :=
    IsHomLift.domain_eq (𝟭 _) (squareZeroPoint k k) d.incl
  have hiso : IsIso (squareZeroBase k k).hom := by
    rw [h]
    exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k))))
  have hφ : IsIso (Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))).op) := hiso
  have := isIso_of_fully_faithful Scheme.Spec
    (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))).op
  have := isIso_of_op (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso
    (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))).2 (inr 1)
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg snd hr

/-- A point of a scheme over `k` has no infinitesimal automorphisms. -/
theorem infinitesimalAut_eq_bot {X : Over (Spec (CommRingCat.of k))} {P : Over X}
    (d : Deformation M (Over.forget X) P) : d.infinitesimalAut = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => Iso.ext ?_
  have := hσ.1
  have h := IsHomLift.fac' (Over.forget X) (𝟙 (squareZeroBase k M)) σ.hom
  simp only [Category.id_comp, eqToHom_trans] at h
  exact Over.OverMorphism.ext (h.trans (eqToHom_refl _ _))

section Families

variable {P : Arrow (Over (Spec (CommRingCat.of k)))}

/-- The closed fibre of a deformation of a scheme is that scheme. -/
theorem isPullback_of_deformation (d : Deformation M Arrow.rightFunc P) :
    IsPullback d.incl.left P.hom d.obj.hom d.incl.right :=
  Arrow.isPullback_of_isStronglyCartesian_rightFunc d.incl d.isStronglyCartesian

/-- The family over the thick point of a trivial deformation of a scheme is the product. -/
theorem isPullback_retraction (t : TrivialDeformation M Arrow.rightFunc P) :
    IsPullback t.retraction.left t.obj.hom P.hom t.retraction.right :=
  Arrow.isPullback_of_isStronglyCartesian_rightFunc t.retraction
    t.retraction_isStronglyCartesian

/-- A pullback of deformations of a scheme is a base change of families. -/
theorem exists_isPullback_of_isPullback {N : Type u} [AddCommGroup N] [Module k N]
    [Module kᵐᵒᵖ N] [IsCentralScalar k N] {d' : Deformation N Arrow.rightFunc P}
    {f : M →ₗ[k] N} {d : Deformation M Arrow.rightFunc P} (h : d'.IsPullback f d) :
    ∃ φ : d'.obj ⟶ d.obj, IsPullback φ.left d'.obj.hom d.obj.hom φ.right := by
  obtain ⟨φ, hφ, -⟩ := h
  exact ⟨φ, Arrow.isPullback_of_isStronglyCartesian_rightFunc φ hφ⟩

/-- A family over the thick point with closed fibre `Y` is a deformation of `Y`. -/
theorem exists_deformation_of_isPullback {Y X : Over (Spec (CommRingCat.of k))} {i : Y ⟶ X}
    {q : Y ⟶ pointBase k} {h : X ⟶ squareZeroBase k M}
    (sq : IsPullback i q h (squareZeroPoint k M)) :
    ∃ d : Deformation M Arrow.rightFunc (Arrow.mk q), d.obj = Arrow.mk h :=
  ⟨⟨Arrow.mk h, Arrow.homMk i (squareZeroPoint k M) sq.w,
    Arrow.isStronglyCartesian_rightFunc_of_isPullback
      (Arrow.homMk i (squareZeroPoint k M) sq.w : Arrow.mk q ⟶ Arrow.mk h) sq⟩, rfl⟩

end Families

end ClassicalLanglands.DeformationTests

end
