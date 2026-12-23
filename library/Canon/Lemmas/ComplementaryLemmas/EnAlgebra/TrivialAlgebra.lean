import Canon.InfinityCat.LittleCubesAlgebras
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.Restriction
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.InitialSection
import Canon.Lemmas.ComplementaryLemmas.LittleCubesTower.Inclusions
import Canon.Lemmas.FurtherTheory.InfinityCat.MapsOverBase
import Canon.Lemmas.FoundationalLemmas.LittleCubes.ProjOperad
import Canon.Lemmas.InfinityCat.CoherentNerveFinal
import Canon.Lemmas.InfinityCat.CoherentStrictPowers
import Canon.Lemmas.InfinityCat.Transport.UliftColimit
import Canon.Lemmas.FurtherNotions.WeaklyAffine.TrivialAlgebra

/-!
# The trivial algebra over the little cubes

A symmetric monoidal infinity-category has an algebra over the little `n`-cubes that sends all maps
of families of cubes to coCartesian edges.  Its underlying object is the unit, and it is initial
among all the algebras, as the empty family of cubes is initial.

## Main results

* `ComplementaryLemmas.EnAlgebra.isStronglyInitial_vertex_zero`
* `ComplementaryLemmas.EnAlgebra.exists_trivialAlgebra`
* `ComplementaryLemmas.EnAlgebra.isUnitVertex_of_isCoCartesianEdge`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

/-- An isomorphism takes strongly initial vertices to strongly initial vertices. -/
theorem isStronglyInitial_app_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {x : X _⦋0⦌}
    (hx : IsStronglyInitial x) : IsStronglyInitial (e.hom.app _ x) := fun n σ hσ => by
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ e.inv) ((congrArg (e.inv.app _) hσ).trans
    (e.hom_inv_id_app_apply _ _))
  exact ⟨τ ≫ e.hom, by rw [reassoc_of% hτ, e.inv_hom_id, Category.comp_id]⟩

/-- An object of a simplicial category with weakly contractible mapping objects from it is strongly
initial in the coherent nerve. -/
theorem isStronglyInitial_vertexOf {C : Type u} [Category.{v} C] [SimplicialCategory C]
    [∀ X Y : C, KanComplex (sHom X Y)] (x : C)
    (h : ∀ y : C, HigherCat.IsWeakEquivalence (toUnit (sHom x y))) :
    IsStronglyInitial (CoherentNerve.vertexOf x) := by
  have : ∀ X Y : Cᵒᵖ, KanComplex (sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (sHom Y.unop X.unop))
  rw [← CoherentNerve.unopNerveIso_app_vertexOf]
  exact isStronglyInitial_app_of_iso _ ((isStronglyFinal_iff_isStronglyInitial_op _).1
    (CoherentNerve.isStronglyFinal_vertexOf (op x) fun y => h y.unop))

/-- There is exactly one morphism from the empty family of cubes to a family. -/
theorem nonempty_unique_hom (k n : ℕ) : Nonempty (Unique (CubeFam.Hom k 0 n)) :=
  ⟨⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩, fun _ => Subtype.ext (funext fun i => i.elim0)⟩

/-- The empty family of cubes is initial. -/
theorem isStronglyInitial_vertex_zero (k : ℕ) :
    IsStronglyInitial (LittleCubesTower.vertex.{u} k 0) := by
  have : ∀ X Y : CubeFam k, KanComplex (sHom X Y) :=
    FoundationalLemmas.LittleCubes.kanComplex_sHom
  let z : CubeFam k := (0 : ℕ)
  refine (isStronglyInitial_ulift_iff _).2 (isStronglyInitial_vertexOf z fun y => ?_)
  obtain ⟨i⟩ := nonempty_unique_hom k y
  have : Unique (z ⟶ y) := i
  have : IsIso (toUnit (sHom z y)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact fun a b _ => (TopCat.toSSetObjEquiv (TopCat.of (z ⟶ y)) d).injective
        (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    · exact fun a => ⟨(TopCat.toSSetObjEquiv (TopCat.of (z ⟶ y)) d).symm
        (ContinuousMap.const _ default), Subsingleton.elim (α := PUnit) _ _⟩
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- A vertex that is strongly initial in a subcomplex is so in its part on some of the vertices. -/
theorem isStronglyInitial_inf_fullSubcomplex {X : SSet.{u}} {S : X.Subcomplex} {P : Set (X _⦋0⦌)}
    {x : (S : SSet.{u}) _⦋0⦌} (hx : IsStronglyInitial x)
    (h : x.1 ∈ (S ⊓ InfinityCat.fullSubcomplex X P).obj (op ⦋0⦌)) :
    IsStronglyInitial (X := (S ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex)) ⟨x.1, h⟩ := by
  intro n σ hσ
  have hle : S ⊓ InfinityCat.fullSubcomplex X P ≤ S := inf_le_left
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ Subcomplex.homOfLE hle)
    (Subtype.ext (congrArg (fun y => y.1) hσ))
  have hmem : Subcomplex.range (τ ≫ S.ι) ≤ S ⊓ InfinityCat.fullSubcomplex X P := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun y => ?_)
    · rintro Δ _ ⟨y, rfl⟩
      exact (τ.app Δ y).2
    · have hy : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        simp [SSet.boundary_obj_eq_univ]
      rw [show (τ ≫ S.ι).app _ y = (σ.app (op ⦋0⦌) ⟨y, hy⟩).1 from
        congrArg (fun φ => (φ.app (op ⦋0⦌) ⟨y, hy⟩).1) hτ]
      exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app (op ⦋0⦌) ⟨y, hy⟩).2.2
  refine ⟨Subcomplex.lift (τ ≫ S.ι) hmem, ?_⟩
  rw [← cancel_mono (S ⊓ InfinityCat.fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι,
    reassoc_of% hτ]
  rfl

section Operad

variable (C : SymmetricMonoidalInfinityCategory.{u}) {O : SSet.{u}} {p : O ⟶ NFin.{u}}

/-- If an operad has an initial object over the empty set, then a symmetric monoidal
infinity-category has an algebra over it with coCartesian edges as values, and it is initial among
all algebras. -/
theorem exists_operadAlgebra_isStronglyInitial {a : O _⦋0⦌} (ha : IsStronglyInitial a)
    (hpa : p.app _ a = NFin.pt 0) :
    ∃ F : O ⟶ C.total, ∃ hF : homVertexEquiv _ _ F ∈ (operadAlgebras p C.proj).obj (op ⦋0⦌),
      IsStronglyInitial (X := (operadAlgebras p C.proj : SSet.{u})) ⟨_, hF⟩ ∧
        ∀ e, IsCoCartesianEdge C.proj (F.app _ e) := by
  obtain ⟨F, hF, hFc⟩ := FurtherNotions.exists_coCartesianSection C
  have hI : (p ≫ F) ≫ C.proj = p := by rw [Category.assoc, hF, Category.comp_id]
  have hop : IsOperadMap p C.proj (p ≫ F) := ⟨hI, fun e he => ⟨(congrArg NFin.IsInertEdge
    (ConcreteCategory.congr_hom (NatTrans.congr_app hI _) e)).mpr he.1, hFc _⟩⟩
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have h₀ : IsStronglyInitial (vertexOfMap (p ≫ F) hI) := by
    refine isStronglyInitial_vertexOfMap (p ≫ F) hI ha (fun e => hFc _) fun m σ hσ _ => ?_
    have ha' : C.proj.app _ ((p ≫ F).app _ a) = NFin.pt 0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hI _) a).trans hpa
    rw [ha'] at hσ ⊢
    obtain ⟨g, hg⟩ := Operators.exists_extension_fibre_zero C ∂Δ[m + 1].ι
      (Subcomplex.lift σ (range_le_fibre _ _ _ hσ))
    exact ⟨g ≫ (fibre C.proj (NFin.pt 0)).ι, by rw [reassoc_of% hg, Subcomplex.lift_ι],
      by rw [Category.assoc, fibre_ι_comp, SSet.comp_const]⟩
  refine ⟨p ≫ F, homVertexEquiv_mem_operadAlgebras.2 hop, ?_, fun e => hFc _⟩
  have h₁ := isStronglyInitial_app_of_iso (FurtherTheory.mapOverIso p C.proj) h₀
  have h₂ : ((FurtherTheory.mapOverIso p C.proj).hom.app _ (vertexOfMap (p ≫ F) hI)).1 =
      homVertexEquiv O C.total (p ≫ F) := by
    rw [homVertexEquiv_eq_yonedaEquiv]
    let v := vertexOfMap (r := C.proj) (p ≫ F) hI
    change (MonoidalClosed.curry (mapOver.ev p C.proj)).app _ v = _
    rw [← SSet.yonedaEquiv.apply_symm_apply v, ← SSet.yonedaEquiv_comp,
      ← MonoidalClosed.curry_natural_left, mapOver.whiskerLeft_yonedaEquiv_symm_ev]
  have h₃ : ∀ (v : ((ihom O).obj NFin.{u}) _⦋0⦌),
      v = SSet.yonedaEquiv (MonoidalClosed.curry (fst O Δ[0] ≫ p)) →
      ∀ h : homVertexEquiv O C.total (p ≫ F) ∈ (fibre ((ihom O).map C.proj) v).obj (op ⦋0⦌),
        IsStronglyInitial (X := (fibre ((ihom O).map C.proj) v : SSet.{u})) ⟨_, h⟩ := by
    rintro _ rfl h
    exact (congrArg _ (Subtype.ext h₂)).mp h₁
  exact isStronglyInitial_inf_fullSubcomplex (h₃ _ (homVertexEquiv_eq_yonedaEquiv p)
    (homVertexEquiv_mem_operadAlgebras.2 hop).1) _

end Operad

section LittleCubes

variable {C : SymmetricMonoidalInfinityCategory.{u}} {n : ℕ}

/-- The object that underlies an algebra with coCartesian edges as values is the unit. -/
theorem isUnitVertex_of_isCoCartesianEdge {F : LittleCubesOperad.lift.{u} n ⟶ C.total}
    (hF : F ≫ C.proj = LittleCubesOperad.liftProj n)
    (hc : ∀ e, IsCoCartesianEdge C.proj (F.app _ e)) :
    IsUnitVertex C.proj (F.app _ (LittleCubesTower.vertex n 1)) := by
  obtain ⟨i⟩ := nonempty_unique_hom n 1
  refine ⟨F.app _ (ULift.up (LittleCubesOperad.edge i.default)), ?_, hc _, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl (by
      funext a
      exact (a : Fin 0).elim0)
  · exact (SSet.δ_naturality_apply F 0 _).symm.trans
      (congrArg (fun v => F.app (op ⦋0⦌) (ULift.up v)) (LittleCubesOperad.δ_zero_edge _))

variable (C n) in
/-- **A symmetric monoidal infinity-category has a trivial algebra over the little cubes**, with
coCartesian edges as values, and it is initial among all algebras. -/
theorem exists_trivialAlgebra : ∃ F : LittleCubesOperad.lift.{u} n ⟶ C.total,
    ∃ hF : homVertexEquiv _ _ F ∈ (littleCubesAlgebras n C).obj (op ⦋0⦌),
      IsHomInitial (littleCubesAlgebras n C : SSet.{u}) ⟨_, hF⟩ ∧
        ∀ e, IsCoCartesianEdge C.proj (F.app _ e) := by
  obtain ⟨F, hF, h, hc⟩ := exists_operadAlgebra_isStronglyInitial C
    (isStronglyInitial_vertex_zero n) (liftProj_vertex 0)
  exact ⟨F, hF, h.isHomInitial, hc⟩

end LittleCubes

end ComplementaryLemmas.EnAlgebra

end
