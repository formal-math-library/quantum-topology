import Canon.InfinityCat.FullSubcomplex
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.DesignatedLift
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Extending lifts through designated vertices

When every vertex has a designated preimage and every boundary whose last vertex is designated
fills, the simplices with designated vertices form a trivial fibration over the base. So a lift
with designated vertices extends from a subcomplex.

## Main results

* `Canon.NerveSection.exists_extension_of_designated`
-/

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen

universe u

namespace Canon

/-- The simplices with designated vertices form a trivial fibration when boundaries ending at
designated vertices fill and designated vertices cover all. -/
theorem rlp_fullSubcomplex_of_designated {E S : SSet.{u}} (p : E ⟶ S) (D : Set (E _⦋0⦌))
    (hsurj : ∀ s : S _⦋0⦌, ∃ z ∈ D, p.app _ z = s)
    (hfill : ∀ (m : ℕ) (a : (∂Δ[m + 1] : SSet.{u}) ⟶ E) (b : Δ[m + 1] ⟶ S),
      a ≫ p = ∂Δ[m + 1].ι ≫ b → a.app _ (SSet.boundaryVertexLast m) ∈ D →
        ∃ σ : Δ[m + 1] ⟶ E, ∂Δ[m + 1].ι ≫ σ = a ∧ σ ≫ p = b) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((InfinityCat.fullSubcomplex E D).ι ≫ p) := by
  rw [SSet.rlp_monomorphisms]
  have hmem : ∀ y : (InfinityCat.fullSubcomplex E D : SSet.{u}) _⦋0⦌, y.1 ∈ D := fun y ↦ by
    simpa using y.2 (𝟙 ⦋0⦌)
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  match m with
  | 0 =>
    obtain ⟨z, hz, hzb⟩ := hsurj (SSet.yonedaEquiv b)
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm ⟨z, fun v ↦ ?_⟩, fac_left := ?_, fac_right := ?_ }⟩⟩
    · obtain rfl : v = 𝟙 ⦋0⦌ := SimplexCategory.isTerminalZero.hom_ext _ _
      simpa using hz
    · exact SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        (w.2 fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
    · exact (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm hzb).trans (SSet.yonedaEquiv.symm_apply_apply b))
  | m + 1 =>
    obtain ⟨σ, hσ, hσ'⟩ := hfill m (a ≫ (InfinityCat.fullSubcomplex E D).ι) b
      ((Category.assoc _ _ _).trans sq.w) (hmem _)
    refine ⟨⟨{ l := SSet.Subcomplex.lift σ ?_, fac_left := ?_, fac_right := ?_ }⟩⟩
    · rintro k _ ⟨w, rfl⟩ v
      rw [← NatTrans.naturality_apply]
      have hy : (Δ[m + 1] : SSet.{u}).map v.op w ∈
          (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj _ := by
        rw [SSet.boundary_obj_eq_univ 0 (m + 1)]
        trivial
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) ⟨_, hy⟩).symm ▸ hmem _
    · exact (cancel_mono (InfinityCat.fullSubcomplex E D).ι).1 hσ
    · exact hσ'

namespace NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {F G : I ⥤ SSet.{u}}

/-- A lift with designated vertices extends from a subcomplex. -/
theorem exists_extension_of_designated (α : F ⟶ G) (D : ∀ c, Set ((F.obj c) _⦋0⦌))
    (hsurj : ∀ c (b : (G.obj c) _⦋0⦌), ∃ z ∈ D c, (α.app c).app _ z = b)
    (hfill : ∀ (c : I) (m : ℕ) (a : (∂Δ[m + 1] : SSet.{u}) ⟶ F.obj c) (b : Δ[m + 1] ⟶ G.obj c),
      a ≫ α.app c = ∂Δ[m + 1].ι ≫ b → a.app _ (SSet.boundaryVertexLast m) ∈ D c →
        ∃ σ : Δ[m + 1] ⟶ F.obj c, ∂Δ[m + 1].ι ≫ σ = a ∧ σ ≫ α.app c = b)
    {p : X ⟶ nerve I} {S : X.Subcomplex} (s : NerveSection (S.ι ≫ p) F)
    (hs : ∀ x : (S : SSet) _⦋0⦌, s.app x ∈ D _) (t : NerveSection p G)
    (h : ∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
      (α.app _).app m (s.app x) = t.app x.1) :
    ∃ u : NerveSection p F, (∀ {m : SimplexCategoryᵒᵖ} (x : (S : SSet).obj m),
        u.app x.1 = s.app x) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (α.app _).app m (u.app x) = t.app x := by
  let σ := RelativeNerve.sectionEquiv s
  let τ := RelativeNerve.sectionEquiv t
  let D' : Set ((relativeNerve F) _⦋0⦌) := {z | z.fibre 0 ∈ D (z.base.obj 0)}
  have key : ∀ {c c' : I} (f : c ⟶ c') (h : c = c'), f = eqToHom h →
      ∀ y ∈ D c, (F.map f).app _ y ∈ D c' := by
    rintro c _ _ rfl rfl y hy
    rwa [eqToHom_refl, CategoryTheory.Functor.map_id]
  have hp := rlp_fullSubcomplex_of_designated (RelativeNerve.mapNat α) D'
    (fun v ↦ by
      obtain ⟨z, hz, hzv⟩ := hsurj (v.base.obj 0) (v.fibre 0)
      refine ⟨{
        base := v.base
        fibre := Fin.cases z fun i ↦ i.elim0
        compat := fun i j h ↦ by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          have h₁ : v.base.map (homOfLE h) = 𝟙 _ := v.base.map_id _
          rw [h₁, CategoryTheory.Functor.map_id]
          exact ((F.obj _).map_id_apply _ _).symm.trans (congrArg (fun k ↦ (F.obj _).map k z)
            (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))) }, hz, ?_⟩
      refine RelativeNerve.Simplex.ext (C := I) rfl (heq_of_eq (funext fun j ↦ ?_))
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hzv)
    fun m a b hab ha ↦ by
      let v : RelativeNerve.Simplex G (m + 1) := SSet.yonedaEquiv b
      have hf : ∀ {k} (w : (∂Δ[m + 1] : SSet.{u}).obj k),
          (RelativeNerve.mapNat α).app k (a.app k w) = v.pull (RelativeNerve.vertexMap w) := by
        intro k w
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hab k) w).trans ?_
        change b.app k w.1 = (relativeNerve G).map (RelativeNerve.vertexMap w).op
            (SSet.yonedaEquiv b)
        rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
        simp
      obtain ⟨l, hl₀, hl₁⟩ := hfill _ m (RelativeNerve.partialMap α v a hf) _
        (RelativeNerve.partialMap_comp_app α v a hf) (by
          let w := SSet.boundaryVertexLast.{u} m
          have hlast : (RelativeNerve.vertexMap w).toOrderHom (Fin.last 0) = Fin.last (m + 1) := rfl
          refine key _ (congrArg v.base.obj hlast)
            ((congrArg v.base.map (Subsingleton.elim _ (eqToHom hlast))).trans
              (eqToHom_map _ _)) _ ?_
          exact key _ _ rfl _ ha)
      obtain ⟨z, hz, hz'⟩ := RelativeNerve.exists_lift_mapNat α v a
        RelativeNerve.initialSegment_mem_boundary hf hl₀ hl₁
      exact ⟨z, hz, hz'.trans (SSet.yonedaEquiv.symm_apply_apply b)⟩
  let i : SSet.uliftFunctor.{u, 0}.obj (S : SSet) ⟶ SSet.uliftFunctor.{u, 0}.obj X :=
    SSet.uliftFunctor.map S.ι
  have : Mono i := by
    have : ∀ m, Mono (i.app m) := fun m ↦ (mono_iff_injective _).2 fun x y e ↦
      ULift.down_injective (Subtype.ext (congrArg ULift.down e))
    exact NatTrans.mono_of_mono_app i
  have := hp i ‹_›
  have sq : CommSq (SSet.Subcomplex.lift (B := InfinityCat.fullSubcomplex _ D') σ.1 (by
        rintro k _ ⟨⟨x⟩, rfl⟩ v
        refine (congrArg (· ∈ D') (NatTrans.naturality_apply σ.1 v.op ⟨x⟩)).mp ?_
        show (RelativeNerve.ofSectionApp s ((S : SSet).map v.op x)).fibre 0 ∈ D _
        exact key _ _ rfl _ (hs _))) i
      ((InfinityCat.fullSubcomplex _ D').ι ≫ RelativeNerve.mapNat α) τ.1 :=
    ⟨NatTrans.ext (funext fun m ↦
      ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ RelativeNerve.Simplex.ext rfl (heq_of_eq
        (funext fun j ↦ by
          show (α.app _).app _ ((F.map _).app _ (s.app _)) = (G.map _).app _ (t.app _)
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) _) _).trans ?_
          exact congrArg ((G.map _).app _) (h _))))⟩
  let g := sq.lift ≫ (InfinityCat.fullSubcomplex _ D').ι
  have hg₀ : i ≫ g = σ.1 := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.fac_left).trans rfl)
  have hg₁ : g ≫ RelativeNerve.mapNat α = τ.1 := (Category.assoc _ _ _).trans sq.fac_right
  have hb : ∀ m x, (g.app m x).base = chain p x.down := fun m x ↦
    (congrArg RelativeNerve.Simplex.base
      (ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ m) x)).trans (τ.2 m x)
  refine ⟨RelativeNerve.sectionEquiv.symm ⟨g, hb⟩, fun {m} x ↦ ?_, fun {m} x ↦ ?_⟩
  · have e : g.app m ⟨x.1⟩ = σ.1.app m ⟨x⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ m) ⟨x⟩
    exact (RelativeNerve.lastValue_congr e _ (Functor.congr_obj (σ.2 m ⟨x⟩) _)).trans
      (congrArg (fun w : NerveSection (S.ι ≫ p) F ↦ w.app x)
        (RelativeNerve.sectionEquiv.symm_apply_apply s))
  · have e : (RelativeNerve.mapNat α).app m (g.app m ⟨x⟩) = τ.1.app m ⟨x⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ m) ⟨x⟩
    refine Eq.trans ?_ (congrArg (fun w : NerveSection p G ↦ w.app x)
      (RelativeNerve.sectionEquiv.symm_apply_apply t))
    refine Eq.trans ?_ (RelativeNerve.lastValue_congr e
      (Functor.congr_obj (hb m ⟨x⟩) _) (Functor.congr_obj (τ.2 m ⟨x⟩) _))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) m) _

end NerveSection

end Canon
