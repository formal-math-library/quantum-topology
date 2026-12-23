import Canon.AlgebraicGeometry.Perfect.Basic
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.Instances.ZMod

/-!
# Sections over the point of the perfect site

Over an algebraically closed field `k` every covering of `Spec k` in the perfect site has a section.
So a presheaf and its sheafification have the same sections over `Spec k`.

## Main results

* `perfectPoint_mem`: a rational point lies in every covering sieve.
* `evaluationIsoSheafify`: sheafification does not change the sections over an object that is
  covered only by its identity.
* `exists_injective_flatSheaf`: an injective flat sheaf with sections that do not vanish on any
  nonempty scheme.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComplementaryLemmas

section Sheafify

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) (X : C)

/-- At an object covered only by its identity a presheaf has the sections of its
sheafification. -/
noncomputable def evaluationIsoSheafify (hX : ∀ S ∈ J X, S.arrows (𝟙 X)) :
    (evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op X) ≅
      presheafToSheaf J _ ⋙ sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op X) :=
  have (P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : IsIso ((toSheafify J P).app (op X)) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · simpa using hX _ (Presheaf.equalizerSieve_mem J (toSheafify J P) a b h)
    · obtain ⟨a, ha⟩ := hX _ (Presheaf.imageSieve_mem J (toSheafify J P) b)
      exact ⟨a, by simpa using ha⟩
  NatIso.ofComponents (fun P => asIso ((toSheafify J P).app (op X))) fun f =>
    congr(($(toSheafify_naturality J f)).app (op X))

/-- A limit of sheafifications has at such an object the limit of the sections. -/
noncomputable def limitSheafifyIso (hX : ∀ S ∈ J X, S.arrows (𝟙 X))
    (A : ℕᵒᵖ ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (limit (A ⋙ presheafToSheaf J _)).obj.obj (op X) ≅
      limit (A ⋙ (evaluation _ _).obj (op X)) :=
  preservesLimitIso (sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op X)) _ ≪≫
    (HasLimit.isoOfNatIso (Functor.isoWhiskerLeft A (evaluationIsoSheafify J X hX))).symm

end Sheafify

section Product

variable {C D I A : Type*} [Category C] [Category D] [Category I] [Category A]
  [HasBinaryProducts C] (Y : I ⥤ C) (G : D ⥤ C) {d : D} (hd : IsTerminal (G.obj d)) (H : Cᵒᵖ ⥤ A)

/-- `H(Y_i) = H(Y_i × G d)` for `G d` terminal. -/
noncomputable def compIsoEvaluation :
    Y.op ⋙ H ≅ ((Y ⋙ prod.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G).op ⋙
      Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj H) ⋙
        (evaluation _ _).obj (op d) :=
  have (X : C) : IsIso (prod.fst : X ⨯ G.obj d ⟶ X) :=
    ⟨prod.lift (𝟙 _) (hd.from _), Limits.prod.hom_ext
      (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
      (hd.hom_ext _ _), prod.lift_fst _ _⟩
  NatIso.ofComponents
    (fun i => H.mapIso (asIso (prod.fst (X := Y.obj i.unop) (Y := G.obj d))).op)
    fun f => by
      refine (H.map_comp _ _).symm.trans (Eq.trans ?_ (H.map_comp _ _))
      exact congrArg _ (Quiver.Hom.unop_inj (prod.map_fst (Y.map f.unop) (𝟙 (G.obj d))).symm)

end Product

section Point

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]

/-- `Spec k` is perfect. -/
theorem isPerfect_spec_of_isAlgClosed : (Spec (.of k)).IsPerfect p := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have h : (p : Γ(Spec (.of k), ⊤)) = 0 := by
    rw [← map_natCast e.symm, CharP.cast_eq_zero k p, map_zero]
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have : IsIso ((Spec (.of k)).absoluteFrobenius p h).appTop := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun a => ?_⟩
    · refine e.injective (frobenius_inj k p ?_)
      change a ^ p = b ^ p at hab
      simp only [frobenius_def, ← map_pow, hab]
    · obtain ⟨b, hb⟩ := (bijective_frobenius k p).2 (e a)
      exact ⟨e.symm b, (map_pow e.symm b p).symm.trans (e.symm_apply_eq.2 hb)⟩
  exact ⟨h, ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (arrowIsoSpecΓOfIsAffine _)).2
    (inferInstanceAs (IsIso (Spec.map _)))⟩

/-- `Spec k` as an object of the perfect site. -/
noncomputable abbrev perfectPoint : PerfectSite p k where
  obj := Over.mk (𝟙 _)
  property := ⟨Over.mk (𝟙 _), 𝟙 _, show LocallyOfFiniteType (𝟙 _) from inferInstance,
    show QuasiCompact (𝟙 _) from inferInstance, isPerfect_spec_of_isAlgClosed p k, fun _ _ => by
      simpa using! Function.bijective_id⟩

variable {k}

omit [CharP k p] in
/-- A nonempty scheme locally of finite type over an algebraically closed field has a rational
point. -/
theorem exists_section_of_isAlgClosed {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [Nonempty X] : ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, -, hx⟩ :=
    nonempty_inter_closedPoints (X := X) Set.univ_nonempty isOpen_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint f x hx, pointOfClosedPoint_comp f x hx⟩

/-- A rational point of a perfect scheme over an algebraically closed field lies in every covering
sieve. -/
theorem perfectPoint_mem {X : PerfectSite p k} {S : Sieve X} (hS : S ∈ PerfectSite.topology p k X)
    (x : perfectPoint p k ⟶ X) : S.arrows x := by
  induction hS with
  | of X R hR =>
    obtain ⟨ι, Y, f, rfl⟩ := R.exists_eq_ofArrows
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
    obtain ⟨hs, he⟩ := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 hR
    obtain ⟨i, y, hy⟩ := hs (x.hom.left (IsLocalRing.closedPoint k))
    have : Etale (f i).hom.left := he i
    have : Nonempty ↥(pullback (f i).hom.left x.hom.left) :=
      ⟨(Scheme.Pullback.exists_preimage_pullback y _ hy).choose⟩
    obtain ⟨s, hs⟩ := exists_section_of_isAlgClosed (pullback.snd (f i).hom.left x.hom.left)
    have hx : (s ≫ pullback.fst _ _) ≫ (f i).hom.left = x.hom.left := by
      rw [Category.assoc, pullback.condition, reassoc_of% hs]
    refine ⟨Y i, ObjectProperty.homMk (Over.homMk (s ≫ pullback.fst _ _) ?_), f i, ⟨i⟩, ?_⟩
    · rw [← Over.w (f i).hom, ← Category.assoc]
      exact (congrArg (· ≫ _) hx).trans (Over.w x.hom)
    · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext hx)
  | top => trivial
  | pullback X S hS Y f ih => exact ih _
  | transitive X S R hS hR ih ih' => simpa using ih' (ih x) (𝟙 _)

end Point

section Flat

variable (p : ℕ) [Fact p.Prime] {U : Scheme.{u}}

/-- The constant group `ℤ/p` on the flat site of `U`: `X ↦ C(X, ℤ/p)`. -/
noncomputable def constantFlatSheaf (U : Scheme.{u}) :
    Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1} :=
  (Scheme.fppfTopology.overPullback _ U).obj ⟨continuousMapPresheafAb (ULift.{u + 1} (ZMod p)),
    .of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheafAb _)⟩

/-- Restriction from `U` to a nonempty `X` is not zero on the constant group `ℤ/p`. -/
theorem constantFlatSheaf_map_ne_zero (X : Over U) [Nonempty X.left] :
    (constantFlatSheaf p U).obj.map (Over.mkIdTerminal.from X).op ≠ 0 := fun h => by
  have := congr((AddCommGrpCat.Hom.hom $h) (ContinuousMap.const U (ULift.up 1)))
  exact one_ne_zero (ULift.up_injective
    (congrArg (fun f : C(X.left, ULift.{u + 1} (ZMod p)) => f (Classical.arbitrary _)) this))

/-- A limit of sections is not zero if the sections over the base restrict to nonzero ones. -/
theorem not_isZero_limit_of_map_ne_zero {Y : ℕ ⥤ Over U} {F : (Over U)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (i : ℕ) (h : F.map (Over.mkIdTerminal.from (Y.obj i)).op ≠ 0) :
    ¬ IsZero (limit (Y.op ⋙ F)) := fun h0 => by
  let c : Cocone Y :=
    { pt := Over.mk (𝟙 _)
      ι := { app i := Over.mkIdTerminal.from (Y.obj i)
             naturality _ _ _ := Over.mkIdTerminal.hom_ext _ _ } }
  exact h ((limit.lift_π (F.mapCone c.op) (op i)).symm.trans
    ((congrArg (· ≫ _) (h0.eq_of_tgt _ 0)).trans zero_comp))

/-- There is an injective flat sheaf on `U` with sections that vanish on no nonempty scheme. -/
theorem exists_injective_flatSheaf (U : Scheme.{u}) :
    ∃ N : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{u + 1}, Injective N ∧
      ∀ X : Over U, Nonempty X.left → N.obj.map (Over.mkIdTerminal.from X).op ≠ 0 := by
  have : EssentiallySmall.{u + 1} (Over U) := inferInstance
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.fppfTopology.over U)
    AddCommGrpCat.{u + 1}
  refine ⟨Injective.under (constantFlatSheaf 2 U), Injective.injective_under _, fun X _ h =>
    constantFlatSheaf_map_ne_zero 2 X ?_⟩
  let i := (sheafToPresheaf _ _).map (Injective.ι (constantFlatSheaf 2 U))
  rw [← cancel_mono (i.app (op X)), zero_comp]
  exact (i.naturality _).trans ((congrArg (_ ≫ ·) h).trans comp_zero)

end Flat

end ComplementaryLemmas
