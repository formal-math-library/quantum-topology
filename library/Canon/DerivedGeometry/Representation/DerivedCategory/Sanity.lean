import Canon.DerivedGeometry.Representation.DerivedCategory
import Canon.DerivedGeometry.Representation.Tuple.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.QuasiIso
import Canon.Lemmas.InfinityCat.FibreLocalization
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FurtherNotions.DerivedRepresentation
import Canon.Models.AdditiveGroupHopf
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Tests for the derived category of representations

A derived category exists.  Its homotopy category is the derived category of the abelian category
of comodules.  So exactly the complexes without homology become zero, and the maps from a
representation to a representation in degree `n` are the elements of `Extⁿ`: there are none for
`n > 0` over the trivial group, while the additive group has a nonzero one in degree one, the
representation by the matrices `(1 t; 0 1)`.

The functor inverts every quasi-isomorphism, so the complexes themselves, in which the zero map
of an acyclic complex is a quasi-isomorphism and no isomorphism, are not the derived category.
Nor is a point, although it inverts everything: homology in degree zero does not factor through
it.
-/

namespace DerivedGeometry.DerivedRepresentationSanity

universe w u

open CategoryTheory Simplicial InfinityCat DerivedGeometry.Koszul Opposite
open scoped TensorProduct

open ComoduleComplexSanity ComoduleTupleSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed in
/-- A localisation inverts the edges at which it localises. -/
theorem invertsEdge_of_isLocalization {C D : SSet.{u}} {f : C ⟶ D} {W : Set (C _⦋1⦌)}
    (h : IsLocalization f W) {e : C _⦋1⦌} (he : e ∈ W) : InvertsEdge f e := by
  obtain ⟨R, hR, -⟩ := h.2 D h.1
  let x := SSet.yonedaEquiv (curry (fst D Δ[0] ≫ 𝟙 D))
  have hv := (FullSubcomplexSanity.vertex_mem_iff _).1 (R.app _ x).2
  have key : (R.app _ x).1 = SSet.yonedaEquiv (curry (fst C Δ[0] ≫ f)) := by
    have h1 : SSet.yonedaEquiv (curry (fst D Δ[0] ≫ 𝟙 D) ≫ R ≫
        (fullSubcomplex _ (invertingFunctors W D)).ι) =
        SSet.yonedaEquiv (curry (fst C Δ[0] ≫ f)) := by
      rw [hR, curry_pre_app, ← Category.assoc, whiskerRight_fst, Category.assoc, Category.comp_id]
    rw [SSet.yonedaEquiv_comp] at h1
    exact h1
  have hf := (key ▸ hv : SSet.yonedaEquiv (curry (fst C Δ[0] ≫ f)) ∈ invertingFunctors W D) e he
  rwa [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc, lift_fst, Category.id_comp] at hf

/-- The functor to the derived category inverts the quasi-isomorphisms of complexes. -/
theorem invertsEdge {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
    {l : nerve (ComoduleTuple k H) ⟶ L} (h : IsDerivedRepresentationCategory k H p l)
    {e : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ ComoduleTuple.quasiIsoEdges) :
    InvertsEdge ((underlying (ComoduleTuple.proj k H)).ι ≫ l) e := by
  obtain ⟨l₀, hl, hloc⟩ := h
  exact EquivalenceSanity.isInvertibleEdge_of_edge_eq
    (congrArg (fun f => f.app _ e) hl)
    (EquivalenceSanity.isInvertibleEdge_map
      (invertsEdge_of_isLocalization hloc he) (underlying p).ι)

/-- The cone of the identity of the trivial line: two lines in degrees one and zero with the
identity as differential. -/
noncomputable def cone : ComoduleComplex k H where
  toComod := scalarComod (k × k) (1 : H) .one
  deg n := if n = 0 then LinearMap.range (LinearMap.inl k k k)
    else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥
  isInternal := by
    let A : ℤ → Submodule k (k × k) := fun n =>
      if n = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥
    change DirectSum.IsInternal A
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
    · refine Submodule.disjoint_def.2 fun x hx hy => ?_
      have hle : ∀ j, j ≠ i → A j ≤ if i = 0 then LinearMap.range (LinearMap.inr k k k)
          else LinearMap.range (LinearMap.inl k k k) ⊔
            if i = 1 then ⊥ else LinearMap.range (LinearMap.inr k k k) := fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0
          simp [A, Ne.symm hj]
        · by_cases hj1 : j = 1
          · subst hj1
            by_cases hi : i = 0 <;> simp [A, hi, Ne.symm hj]
          · simp [A, hj0, hj1]
      have hy' := iSup₂_le (f := fun j (_ : j ≠ i) => A j) hle hy
      by_cases h0 : i = 0
      · subst h0
        obtain ⟨a, rfl⟩ := hy'
        obtain ⟨b, hb⟩ := hx
        have e : (0 : k) = a := congrArg Prod.snd hb
        simp [← e]
      · by_cases h1 : i = 1
        · subst h1
          simp only [one_ne_zero, if_false, if_true, sup_bot_eq] at hy'
          obtain ⟨a, rfl⟩ := hy'
          obtain ⟨b, hb⟩ := hx
          have e : (0 : k) = a := congrArg Prod.fst hb
          simp [← e]
        · simpa [A, h0, h1] using hx
    · refine eq_top_iff.2 fun x _ => ?_
      rw [show x = LinearMap.inl k k k x.1 + LinearMap.inr k k k x.2 by simp]
      exact add_mem (Submodule.mem_iSup_of_mem 0 ⟨x.1, rfl⟩)
        (Submodule.mem_iSup_of_mem 1 ⟨x.2, rfl⟩)
  coact_mem {n x} hx :=
    ⟨(⟨x, hx⟩ : ↥(if n = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n = 1 then LinearMap.range (LinearMap.inr k k k) else
        (⊥ : Submodule k (k × k)))) ⊗ₜ[k] (1 : H), rfl⟩
  d := Comod.ofHom (LinearMap.inl k k k ∘ₗ LinearMap.snd k k k) (LinearMap.ext fun _ => rfl)
  d_mem {n x} hx := by
    change ((x : k × k).2, (0 : k)) ∈ (if n - 1 = 0 then LinearMap.range (LinearMap.inl k k k)
      else if n - 1 = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥)
    by_cases h1 : n = 1
    · subst h1
      exact ⟨(x : k × k).2, rfl⟩
    · have h2 : (x : k × k).2 = 0 := by
        change x ∈ (if n = 0 then LinearMap.range (LinearMap.inl k k k)
          else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥) at hx
        by_cases h0 : n = 0
        · rw [if_pos h0] at hx
          obtain ⟨a, rfl⟩ := hx
          rfl
        · rw [if_neg h0, if_neg h1] at hx
          exact congrArg Prod.snd (show (x : k × k) = 0 from hx)
      rw [h2]
      exact zero_mem _
  d_d := Comod.hom_ext (LinearMap.ext fun _ => rfl)

theorem homologyVanishes_cone (n : ℤ) :
    (cone (k := k) (H := H)).toDGModule.HomologyVanishes n := by
  intro x hx
  have h2 : (x : k × k).2 = 0 := congrArg Prod.fst (hx.2 : ((x : k × k).2, (0 : k)) = 0)
  have hm : x ∈ (if n = 0 then LinearMap.range (LinearMap.inl k k k)
    else if n = 1 then LinearMap.range (LinearMap.inr k k k) else ⊥) := hx.1
  by_cases h0 : n = 0
  · subst h0
    refine ⟨((0 : k), (x : k × k).1), ?_, Prod.ext rfl h2.symm⟩
    exact ⟨(x : k × k).1, rfl⟩
  · have hz : x = (0 : k × k) := by
      by_cases h1 : n = 1
      · rw [if_neg h0, if_pos h1] at hm
        obtain ⟨a, rfl⟩ := hm
        exact Prod.ext rfl h2
      · rw [if_neg h0, if_neg h1] at hm
        exact (Submodule.mem_bot k).1 hm
    rw [hz]
    exact zero_mem _

/-- The complexes themselves are not their derived category: the zero map of an acyclic nonzero
complex is a quasi-isomorphism, and it is no isomorphism. -/
theorem not_isDerived_id :
    ¬ IsDerivedRepresentationCategory k H (ComoduleTuple.proj k H)
      (𝟙 (nerve (ComoduleTuple k H))) := by
  intro h
  let M : ComoduleComplex k H := cone
  let f := zeroMap M M
  have hi : f.1.indexHom = 𝟙 (FinPtd.of 1 : FinPtd.{u}) := rfl
  have hmem : ComposableArrows.mk₁ f ∈
      (underlying (ComoduleTuple.proj k H)).obj (Opposite.op ⦋1⦌) :=
    ⟨(SimplexCategory.const _ _ 0).op, ComposableArrows.ext₁ rfl rfl rfl⟩
  have hq : ModuleTuple.IsQuasiIso ((ComoduleTuple.forget k H).map f) :=
    ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of 1 : FinPtd.{u}))), fun (a : Fin 1) (j : Fin 1) _ n =>
      ⟨fun y hy => ⟨0, zero_mem _, by
        have hb := homologyVanishes_cone (k := k) (H := H) n hy
        exact Eq.mpr (congrArg (· ∈ _) (zero_sub y)) (neg_mem hb)⟩,
      fun x hx _ => homologyVanishes_cone (k := k) (H := H) n hx⟩⟩
  have hinv := invertsEdge h (e := ⟨_, hmem⟩) hq
  have hinv' : IsInvertibleEdge
      (SSet.Edge.mk' (X := nerve (ComoduleTuple k H)) (ComposableArrows.mk₁ f)) := hinv
  have hiso : IsIso f := (EquivalenceSanity.isInvertibleEdge_nerve_iff f).1
    (EquivalenceSanity.isInvertibleEdge_of_edge_eq
      (f := SSet.Edge.mk' (X := nerve (ComoduleTuple k H)) (ComposableArrows.mk₁ f))
      (f' := nerve.edgeMk f)
      (nerve.edgeMk_edge f).symm hinv')
  let x : ∀ a : Fin 1, M.toDGModule.Homog := fun _ => ⟨0, ((1 : k), (0 : k)), ⟨1, rfl⟩⟩
  have e : (((inv f ≫ f).1.maps (0 : Fin 1)).toFun x) = (x 0).val :=
    congrArg (fun g : ComoduleTuple.single M ⟶ ComoduleTuple.single M =>
      (g.1.maps (0 : Fin 1)).toFun x) (IsIso.inv_hom_id f)
  have e' : ((1 : k), (0 : k)) = ((0 : k), (0 : k)) :=
    e.symm.trans (smul_eq_zero_of_right _ rfl)
  exact one_ne_zero (congrArg Prod.fst e')

open ComoduleTuple

/-- A simplex of the underlying infinity-category lies over the pointed set with one point. -/
theorem comp_toFinPtd_eq_const {Δ : SimplexCategoryᵒᵖ}
    (x : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}).obj Δ) :
    (show ComposableArrows (ComoduleTuple k H) Δ.unop.len from x.1) ⋙ toFinPtd k H =
      (Functor.const _).obj (FinPtd.of 1) := by
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
  refine hf.symm.trans (CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_)
  exact (Category.id_comp _).symm

/-- A functor on the fibre category, as a map on the underlying infinity-category. -/
noncomputable def underlyingMap {B : Type (u + 1)} [Category.{u} B] (F : Point k H ⥤ B) :
    (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ nerve B where
  app _ := ↾fun x => Functor.Fiber.inducedFunctor (comp_toFinPtd_eq_const x) ⋙ F
  naturality _ _ _ := rfl

/-- Homology in degree zero, on the complexes of comodules. -/
noncomputable def homologyZero : Point k H ⥤ ModuleCat.{u} k :=
  toCochainFunctor k H ⋙ (Comod.forget k H).mapHomologicalComplex _ ⋙
    HomologicalComplex.homologyFunctor _ _ 0

/-- A quasi-isomorphism is an isomorphism on homology in degree zero. -/
theorem isIso_homologyZero {X Y : Point k H} (φ : X ⟶ Y)
    (h : ModuleTuple.IsQuasiIso ((forget k H).map φ.1)) : IsIso (homologyZero.map φ) := by
  have := (isQuasiIso_iff_quasiIso φ).1 h
  exact (quasiIsoAt_iff_isIso_homologyMap
    (((Comod.forget k H).mapHomologicalComplex _).map ((toCochainFunctor k H).map φ)) 0).1
      inferInstance

/-- A line in degree zero has homology in degree zero and a line in degree one has none. -/
theorem not_homologyZero_iso :
    ¬ Nonempty (homologyZero.obj (point (line (1 : H) (.one (R := k)) 0)) ≅
      homologyZero.obj (point (line (1 : H) (.one (R := k)) 1))) := by
  rintro ⟨e⟩
  have hX : ∀ n i : ℤ, -i ≠ n → Limits.IsZero
      ((((Comod.forget k H).mapHomologicalComplex _).obj
        (line (1 : H) (.one (R := k)) n).toCochain).X i) := fun n i hi => by
    refine @ModuleCat.isZero_of_subsingleton _ _ _ ?_
    change Subsingleton ↥(if -i = n then (⊤ : Submodule k k) else ⊥)
    rw [if_neg hi]
    infer_instance
  have h1 := (HomologicalComplex.ExactAt.of_isZero (hX 1 0 (by omega))).isZero_homology
  have h0 := Limits.IsZero.of_iso h1 e
  let K := ((Comod.forget k H).mapHomologicalComplex _).obj
        (line (1 : H) (.one (R := k)) 0).toCochain
  have hex : K.ExactAt 0 := (K.exactAt_iff_isZero_homology 0).2 h0
  rw [K.exactAt_iff' (-1) 0 1 (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at hex
  have hmem : (1 : k) ∈ (if -(0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥) := by simp
  obtain ⟨y, hy⟩ := hex ⟨(1 : k), hmem⟩
    (show (K.d 0 1).hom _ = 0 by
      rw [(hX 0 1 (by omega)).eq_of_tgt (K.d 0 1) 0]
      rfl)
  have hy' := (hX 0 (-1) (by omega)).eq_of_src (K.d (-1) 0) 0
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'_obj_f, hy'] at hy
  exact one_ne_zero (α := k) (congrArg Subtype.val hy.symm)

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed in
/-- The pointed set with one point is not the derived category. -/
theorem not_isDerived_proj :
    ¬ IsDerivedRepresentationCategory k H (𝟙 NFin.{u + 1}) (ComoduleTuple.proj k H) := by
  intro h
  obtain ⟨l₀, -, hloc⟩ := h
  let B := nerve (ModuleCat.{u} k)
  let C : SSet.{u + 1} := underlying (ComoduleTuple.proj k H)
  let G : C ⟶ B := underlyingMap homologyZero
  obtain ⟨R, hR, hE⟩ := hloc.2 B inferInstance
  let v : (fullSubcomplex ((ihom C).obj B) (invertingFunctors quasiIsoEdges B) :
      SSet) _⦋0⦌ :=
    ⟨SSet.yonedaEquiv (curry (fst C Δ[0] ≫ G)),
      (FullSubcomplexSanity.vertex_mem_iff _).2 fun e he => by
        rw [Equiv.symm_apply_apply, uncurry_curry, ← Category.assoc, lift_fst, Category.id_comp]
        let φ := (Functor.Fiber.inducedFunctor (comp_toFinPtd_eq_const e)).map
          (homOfLE (Fin.zero_le (1 : Fin 2)))
        have : IsIso (homologyZero.map φ) := isIso_homologyZero φ he
        exact EquivalenceSanity.isInvertibleEdge_of_edge_eq
          (f := nerve.edgeMk (homologyZero.map φ)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
          ((EquivalenceSanity.isInvertibleEdge_nerve_iff _).2 this)⟩
  obtain ⟨x, e, he⟩ := EquivalenceSanity.exists_invertible_edge_of_isEquivalence hE v
  have hF : ∀ c : C _⦋0⦌, Nonempty
      (nerveEquiv ((LocalizationSanity.evalObj (l₀.app _ c)).app _ x) ≅
        nerveEquiv (G.app _ c)) := fun c => by
    let F := (fullSubcomplex ((ihom C).obj B) (invertingFunctors quasiIsoEdges B)).ι ≫
      LocalizationSanity.evalObj c
    have hsrc : F.app _ (R.app _ x) = (LocalizationSanity.evalObj (l₀.app _ c)).app _ x := by
      have hcomp : R ≫ F = LocalizationSanity.evalObj (l₀.app _ c) := by
        rw [← LocalizationSanity.pre_evalObj l₀ c, ← hR, Category.assoc]
      exact congrArg (fun φ : _ ⟶ B => φ.app (op ⦋0⦌) x) hcomp
    have htgt : F.app _ v = G.app _ c := LocalizationSanity.evalObj_vertex G c
    rw [← hsrc, ← htgt]
    have hi := EquivalenceSanity.isInvertibleEdge_map he F
    exact ⟨@asIso _ _ _ _ (nerve.homEquiv (e.map F))
      ((EquivalenceSanity.isInvertibleEdge_nerve_iff _).1
        (EquivalenceSanity.isInvertibleEdge_of_edge_eq
          (congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply (e.map F))).symm hi))⟩
  let c : ℤ → C _⦋0⦌ := fun n => objectVertex (line (1 : H) (.one (R := k)) n)
  have hc : l₀.app (op ⦋0⦌) (c 0) = l₀.app _ (c 1) :=
    Subtype.ext (((vertex_mem_fibre_iff (𝟙 NFin.{u + 1}) _ _).1 (l₀.app _ (c 0)).2).trans
      ((vertex_mem_fibre_iff (𝟙 NFin.{u + 1}) _ _).1 (l₀.app _ (c 1)).2).symm)
  obtain ⟨i0⟩ := hF (c 0)
  obtain ⟨i1⟩ := hF (c 1)
  exact not_homologyZero_iso (k := k) (H := H)
    ⟨i0.symm ≪≫ eqToIso (by rw [hc]) ≪≫ i1⟩

/-- The derived category exists: gluing a localisation of the complexes into the operator category
gives one. -/
theorem exists_isDerived (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H] :
    ∃ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L),
      l ≫ p = ComoduleTuple.proj k H ∧ IsDerivedRepresentationCategory k H p l :=
  let ⟨L, p, l, l₀, hp, hl, h⟩ := exists_isLocalization_fibre (ComoduleTuple.proj k H) (NFin.pt 1) _
  ⟨L, p, l, hp, l₀, hl, h⟩

section Homotopy

variable {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The homotopy category of the derived category is the derived category of the abelian category
of comodules, and complexes go to themselves. -/
theorem exists_equivalence [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l) :
    ∃ E : ((SSet.truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory ≌
        DerivedCategory (Comod.{u, u, u} k H),
      ∀ (M : ComoduleComplex k H) (x : (underlying p : SSet.{u + 1}) _⦋0⦌),
        x.1 = l.app _ (objectVertex M).1 →
          Nonempty (E.functor.obj (SSet.hoObj x) ≅ DerivedCategory.Q.obj M.toCochain) := by
  obtain ⟨E, hE⟩ := FurtherNotions.DerivedRepresentation.exists_equivalence h
  exact ⟨E, fun M x hx => hE ⟨h, x, hx, ⟨Iso.refl _⟩⟩⟩

/-- A complex is zero in the derived category exactly when it has no homology. -/
theorem isZero_hoObj_iff (h : IsDerivedRepresentationCategory k H p l) (M : ComoduleComplex k H)
    {x : (underlying p : SSet.{u + 1}) _⦋0⦌} (hx : x.1 = l.app _ (objectVertex M).1) :
    Limits.IsZero (SSet.hoObj x) ↔ ∀ n, M.toDGModule.HomologyVanishes n :=
  FurtherNotions.DerivedRepresentation.isZero_iff h ⟨h, x, hx, ⟨Iso.refl _⟩⟩

/-- The comodule `V` in degree `n`, as a complex. -/
noncomputable abbrev inDegree (V : Comod.{u, u, u} k H) (n : ℤ) : ComoduleComplex k H :=
  .ofCochain ((HomologicalComplex.single _ (ComplexShape.up ℤ) (-n)).obj V)

/-- The maps from a comodule `V` to a comodule `W` in degree `n` in the derived category are the
elements of `Extⁿ(V, W)`. -/
theorem nonempty_hom_equiv_ext [HasExt.{w} (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l) (V W : Comod.{u, u, u} k H) (n : ℕ)
    {x y : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = l.app _ (objectVertex (inDegree V 0)).1)
    (hy : y.1 = l.app _ (objectVertex (inDegree W n)).1) :
    Nonempty ((SSet.hoObj x ⟶ SSet.hoObj y) ≃ Abelian.Ext.{w} V W n) :=
  FurtherNotions.DerivedRepresentation.nonempty_hom_equiv_ext h ⟨h, x, hx, ⟨Iso.refl _⟩⟩
    ⟨h, y, hy, ⟨Iso.refl _⟩⟩ ⟨(ComoduleComplex.toCochainIso _).symm⟩
    ⟨(ComoduleComplex.toCochainIso _).symm⟩

end Homotopy

section TrivialGroup

/-- Over the trivial group each representation is projective: it is a vector space. -/
theorem projective_trivialGroup (V : Comod.{u, u, u} k k) : Projective V where
  factors {X Y} f e _ := by
    have hX (X : Comod.{u, u, u} k k) : X.coact = (TensorProduct.mk k X k).flip 1 := by
      rw [← X.counit, show Coalgebra.counit (R := k) (A := k) = .id from rfl, LinearMap.lTensor_id,
        LinearMap.id_comp]
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Comod.Hom.toLinearMap e)
      (Comod.Hom.toLinearMap f)
      ((ModuleCat.epi_iff_surjective _).1 ((Comod.forget k k).map_epi e))
    refine ⟨Comod.ofHom s ?_, Comod.hom_ext hs⟩
    rw [hX, hX]
    rfl

/-- In the derived category of vector spaces there are no maps from a vector space to one in a
positive degree. -/
theorem subsingleton_hom_trivialGroup {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
    {l : nerve (ComoduleTuple k k) ⟶ L} (h : IsDerivedRepresentationCategory k k p l)
    (V W : Comod.{u, u, u} k k) (n : ℕ) {x y : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = l.app _ (objectVertex (inDegree V 0)).1)
    (hy : y.1 = l.app _ (objectVertex (inDegree W (n + 1 : ℕ))).1) :
    Subsingleton (SSet.hoObj x ⟶ SSet.hoObj y) := by
  have := HasExt.standard (Comod.{u, u, u} k k)
  have := projective_trivialGroup V
  obtain ⟨e⟩ := nonempty_hom_equiv_ext h V W _ hx hy
  exact e.subsingleton_congr.2 (Abelian.Ext.subsingleton_of_projective V W n)

end TrivialGroup

section AdditiveGroup

open AdditiveGroupHopf Polynomial

/-- The trivial representation of the additive group over `ℚ`. -/
noncomputable abbrev trivialLine : Comod.{0, 0, 0} ℚ ℚ[X] :=
  scalarComod ℚ 1 .one

/-- The representation of the additive group on `ℚ²` by the matrices `(1 t; 0 1)`. -/
noncomputable def shear : Comod.{0, 0, 0} ℚ ℚ[X] where
  carrier := ℚ × ℚ
  coact := (TensorProduct.mk ℚ (ℚ × ℚ) ℚ[X]).flip 1 +
    (TensorProduct.mk ℚ (ℚ × ℚ) ℚ[X]).flip X ∘ₗ LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ
  coassoc := by
    refine LinearMap.ext fun v => ?_
    simp [ga_comul_X, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
    rw [show ((0 : ℚ), (0 : ℚ)) = 0 from rfl, TensorProduct.zero_tmul]
    abel
  counit := by
    refine LinearMap.ext fun v => ?_
    simp [ga_counit_X]

/-- The line of the invariants of `shear` and its quotient. -/
noncomputable def extension : ShortComplex (Comod.{0, 0, 0} ℚ ℚ[X]) where
  X₁ := trivialLine
  X₂ := shear
  X₃ := trivialLine
  f := Comod.ofHom (LinearMap.inl ℚ ℚ ℚ) (LinearMap.ext fun v : ℚ => by
    change (v, (0 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ[X]) + (0 : ℚ × ℚ) ⊗ₜ[ℚ] X = (v, (0 : ℚ)) ⊗ₜ[ℚ] 1
    simp)
  g := Comod.ofHom (LinearMap.snd ℚ ℚ ℚ) (LinearMap.ext fun v : ℚ × ℚ => by
    change v.2 ⊗ₜ[ℚ] (1 : ℚ[X]) = (LinearMap.snd ℚ ℚ ℚ).rTensor ℚ[X]
      (v ⊗ₜ[ℚ] (1 : ℚ[X]) + (v.2, (0 : ℚ)) ⊗ₜ[ℚ] X)
    simp)
  zero := Comod.hom_ext (LinearMap.ext fun _ => rfl)

theorem shortExact_extension : extension.ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (Comod.forget ℚ ℚ[X]),
      ShortComplex.moduleCat_exact_iff]
    exact fun v hv => ⟨(v : ℚ × ℚ).1, Prod.ext rfl (Eq.symm hv)⟩
  mono_f := (Comod.forget ℚ ℚ[X]).mono_of_mono_map ((ModuleCat.mono_iff_injective _).2
    fun _ _ h => congrArg Prod.fst h)
  epi_g := (Comod.forget ℚ ℚ[X]).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2
    fun v => ⟨((0 : ℚ), (v : ℚ)), rfl⟩)

/-- The extension does not split. -/
theorem not_splits (s : trivialLine ⟶ shear) : s ≫ extension.g ≠ 𝟙 trivialLine := by
  intro h
  let v : ℚ × ℚ := Comod.Hom.toLinearMap s (1 : ℚ)
  have hv : v.2 = 1 := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap h) (1 : ℚ)
  have e : v ⊗ₜ[ℚ] (1 : ℚ[X]) + (v.2, (0 : ℚ)) ⊗ₜ[ℚ] X = v ⊗ₜ[ℚ] 1 :=
    Comod.Hom.comm_apply s (1 : ℚ)
  have e' := congrArg (fun t => TensorProduct.lid ℚ ℚ[X] ((LinearMap.fst ℚ ℚ ℚ).rTensor ℚ[X] t)) e
  simp [hv] at e'

/-- In the derived category of the additive group there is a nonzero map from the trivial
representation to itself in degree one, although the complexes have none. -/
theorem nontrivial_hom_additiveGroup {L : SSet.{1}} {p : L ⟶ NFin.{1}}
    {l : nerve (ComoduleTuple ℚ ℚ[X]) ⟶ L} (h : IsDerivedRepresentationCategory ℚ ℚ[X] p l)
    {x y : (underlying p : SSet.{1}) _⦋0⦌}
    (hx : x.1 = l.app _ (objectVertex (inDegree trivialLine 0)).1)
    (hy : y.1 = l.app _ (objectVertex (inDegree trivialLine 1)).1) :
    Nontrivial (SSet.hoObj x ⟶ SSet.hoObj y) := by
  have := HasExt.standard (Comod.{0, 0, 0} ℚ ℚ[X])
  obtain ⟨e⟩ := nonempty_hom_equiv_ext h trivialLine trivialLine 1 hx hy
  rw [← not_subsingleton_iff_nontrivial, e.subsingleton_congr]
  intro hs
  obtain ⟨s, hs⟩ := Abelian.Ext.covariant_sequence_exact₃ trivialLine shortExact_extension
    (.mk₀ (𝟙 trivialLine)) (zero_add 1) (hs.elim _ _)
  obtain ⟨s, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 s
  rw [Abelian.Ext.mk₀_comp_mk₀] at hs
  exact not_splits s ((Abelian.Ext.mk₀_bijective _ _).1 hs)

end AdditiveGroup

end DerivedGeometry.DerivedRepresentationSanity
