import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSerre
import Canon.Lemmas.EtaleDuality.Noetherian.FibrePoints
import Canon.Lemmas.EtaleDuality.Noetherian.VanishingLocus
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Generator.Basic

/-!
# Noetherian étale sheaves

Let `R` be a finite ring and `X` a locally noetherian scheme. The free sheaf of `R`-modules of a
quasi-compact étale scheme `U` over `X` is a noetherian object: the number of the geometric points
of the fibres of `U` is bounded, so that finitely many sections over products of copies of `U` give
all sections locally. Subsheaves are thus determined by open subsets of these products, which are
noetherian schemes.

## Main definitions and results

* `EtaleDuality.isNoetherianObject_of_sections`: a criterion for noetherian sheaves.
* `EtaleDuality.freeSheaf R U`: the free sheaf, noetherian for quasi-compact `U`.
* `EtaleDuality.isSeparating_isNoetherianObject`: noetherian sheaves separate the morphisms.
-/

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

/-- Finitely many morphisms that agree at a point of a site agree near the point. -/
theorem exists_forall_comp_eq {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (Φ : J.Point) {U W : C} (x : Φ.fiber.obj W) (S : Finset (W ⟶ U)) :
    ∃ (Z : C) (f : Z ⟶ W) (z : Φ.fiber.obj Z), Φ.fiber.map f z = x ∧
      ∀ g ∈ S, ∀ g' ∈ S, Φ.fiber.map g x = Φ.fiber.map g' x → f ≫ g = f ≫ g' := by
  classical
  suffices ∀ T : Finset ((W ⟶ U) × (W ⟶ U)), ∃ (Z : C) (f : Z ⟶ W) (z : Φ.fiber.obj Z),
      Φ.fiber.map f z = x ∧ ∀ p ∈ T, Φ.fiber.map p.1 x = Φ.fiber.map p.2 x → f ≫ p.1 = f ≫ p.2 by
    obtain ⟨Z, f, z, hz, h⟩ := this (S ×ˢ S)
    exact ⟨Z, f, z, hz, fun g hg g' hg' ↦ h (g, g') (Finset.mem_product.2 ⟨hg, hg'⟩)⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨W, 𝟙 W, x, by simp, by simp⟩
  | insert p T _ ih =>
    obtain ⟨Z, f, z, rfl, h⟩ := ih
    by_cases hp : Φ.fiber.map p.1 (Φ.fiber.map f z) = Φ.fiber.map p.2 (Φ.fiber.map f z)
    · let u := Φ.fiber.elementsMk U (Φ.fiber.map p.1 (Φ.fiber.map f z))
      let a : Φ.fiber.elementsMk Z z ⟶ u := CategoryOfElements.homMk _ _ (f ≫ p.1) (by simp [u])
      let b : Φ.fiber.elementsMk Z z ⟶ u :=
        CategoryOfElements.homMk _ _ (f ≫ p.2) (by simp [u, hp])
      have e : (IsCofiltered.eqHom a b).1 ≫ f ≫ p.1 = (IsCofiltered.eqHom a b).1 ≫ f ≫ p.2 :=
        congr(($(IsCofiltered.eq_condition a b)).1)
      refine ⟨_, (IsCofiltered.eqHom a b).1 ≫ f, (IsCofiltered.eq a b).2, ?_, ?_⟩
      · rw [Functor.map_comp_apply, (IsCofiltered.eqHom a b).2]
      · intro q hq hq'
        obtain rfl | hq := Finset.mem_insert.1 hq
        · simpa using e
        · simp only [Category.assoc, h q hq hq']
    · refine ⟨Z, f, z, rfl, fun q hq hq' ↦ ?_⟩
      obtain rfl | hq := Finset.mem_insert.1 hq
      · exact (hp hq').elim
      · exact h q hq hq'

variable {X : Scheme.{u}}

/-- Every point of a scheme is the image of a geometric point. -/
theorem exists_geometricPoint (x : X) : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω)
    (s : Spec (.of Ω) ⟶ X), s default = x :=
  ⟨SeparableClosure (X.residueField x), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫ X.fromSpecResidueField x, by
      rw [Hom.comp_apply]
      exact X.fromSpecResidueField_apply x _⟩

/-- Among finitely many morphisms to a quasi-compact étale scheme, only a bounded number is
different near a given point. -/
theorem exists_card_image_le (U : X.Etale) [CompactSpace U.left] :
    ∃ d : ℕ, ∀ {W : X.Etale} (S : Set (W ⟶ U)) (_ : S.Finite) (w : W.left),
      ∃ (Z : X.Etale) (f : Z ⟶ W), w ∈ Set.range f.left ∧ ((f ≫ ·) '' S).ncard ≤ d := by
  classical
  obtain ⟨d, hd⟩ := exists_card_le (U := U.left) U.hom
  refine ⟨d, fun {W} S hS w ↦ ?_⟩
  obtain ⟨Ω, _, _, s, rfl⟩ := exists_geometricPoint w
  let Φ := pointSmallEtale (s ≫ W.hom)
  let x : Φ.fiber.obj W := Over.homMk s rfl
  obtain ⟨Z, f, z, hz, h⟩ := exists_forall_comp_eq Φ x hS.toFinset
  let z' : Spec (.of Ω) ⟶ Z.left := z.left
  have hz' : z' ≫ f.left = s := congrArg CommaMorphism.left hz
  refine ⟨Z, f, ⟨z' default, by rw [← hz', Hom.comp_apply]⟩, ?_⟩
  have hg (g : W ⟶ U) : Φ.fiber.map (f ≫ g) z = Φ.fiber.map g x := by
    rw [Functor.map_comp_apply, hz]
  have hinj : Set.InjOn (fun g : Z ⟶ U ↦ z' ≫ g.left) ((f ≫ ·) '' S) := by
    rintro _ ⟨g, hgS, rfl⟩ _ ⟨g', hgS', rfl⟩ e
    refine h g (hS.mem_toFinset.2 hgS) g' (hS.mem_toFinset.2 hgS') ?_
    rw [← hg, ← hg]
    exact Over.OverMorphism.ext e
  have hfin := (hS.image (f ≫ ·)).image (fun g : Z ⟶ U ↦ z' ≫ g.left)
  rw [← hinj.ncard_image, Set.ncard_eq_toFinset_card _ hfin]
  refine hd Ω (s ≫ W.hom) _ fun t ht ↦ ?_
  obtain ⟨g, -, rfl⟩ := hfin.mem_toFinset.1 ht
  have e₁ : g.left ≫ U.hom = Z.hom := MorphismProperty.Over.w g
  have e₂ : z' ≫ Z.hom = s ≫ W.hom := Over.w z
  exact (Category.assoc _ _ _).trans ((congrArg (z' ≫ ·) e₁).trans e₂)

variable {R : Type u} [Ring R] {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)}

/-- A sheaf of modules is noetherian, if finitely many sections over noetherian étale schemes give
all its nonzero sections, locally. -/
theorem isNoetherianObject_of_sections {ι : Type*} [Finite ι] {V : ι → X.Etale}
    [∀ i, NoetherianSpace (V i).left] (t : ∀ i, F.obj.obj (op (V i)))
    (h : ∀ (W : X.Etale) (s : F.obj.obj (op W)) (w : W.left), ∃ (Z : X.Etale) (f : Z ⟶ W),
      w ∈ Set.range f.left ∧ (F.obj.map f.op s = 0 ∨
        ∃ (i : ι) (g : Z ⟶ V i), F.obj.map f.op s = F.obj.map g.op (t i))) :
    IsNoetherianObject F := by
  let π (G : Subobject F) {W : X.Etale} (s : F.obj.obj (op W)) :
      (cokernel G.arrow : Sheaf _ _).obj.obj (op W) := (cokernel.π G.arrow).hom.app _ s
  have hπ (G : Subobject F) {W Z : X.Etale} (f : Z ⟶ W) (s : F.obj.obj (op W)) :
      (cokernel G.arrow : Sheaf _ _).obj.map f.op (π G s) = π G (F.obj.map f.op s) :=
    (NatTrans.naturality_apply (cokernel.π G.arrow).hom f.op s).symm
  let Φ (G : Subobject F) (i : ι) : (V i).left.Opens := vanishingLocus (π G (t i))
  have hΦ {G G' : Subobject F} (hG : Φ G ≤ Φ G') : G ≤ G' := by
    refine Subobject.le_of_comm (Abelian.monoLift G'.arrow G.arrow ?_) (Abelian.monoLift_comp _ _ _)
    refine Sheaf.hom_ext (NatTrans.ext (funext fun W ↦
      ModuleCat.hom_ext (LinearMap.ext fun g ↦ ?_)))
    let s : F.obj.obj W := G.arrow.hom.app W g
    have hs : π G s = 0 := congr(($(cokernel.condition G.arrow)).hom.app W g)
    refine eq_zero_of_forall_mem (t := π G' s) fun w ↦ ?_
    obtain ⟨Z, f, hw, h⟩ := h W.unop s w
    refine ⟨Z, f, ?_, hw⟩
    rw [hπ]
    obtain h | ⟨i, k, h⟩ := h
    · rw [h]
      exact map_zero _
    · have h' : (cokernel G.arrow : Sheaf _ _).obj.map k.op (π G (t i)) = 0 := by
        rw [hπ, ← h, ← hπ, hs, map_zero]
      rw [h, ← hπ]
      exact (map_eq_zero_iff k).2 fun z ↦ hG i ((map_eq_zero_iff k).1 h' z)
  have hΦ' {G G' : Subobject F} (hG : G ≤ G') : Φ G ≤ Φ G' := by
    intro i v ⟨W, f, hf, hv⟩
    refine ⟨W, f, ?_, hv⟩
    have h' : G.arrow ≫ cokernel.π G'.arrow = 0 := by
      rw [← Subobject.ofLE_arrow hG, Category.assoc, cokernel.condition, comp_zero]
    have e (s : F.obj.obj (op W)) :
        (cokernel.desc G.arrow (cokernel.π G'.arrow) h').hom.app _ (π G s) = π G' s :=
      congr(($(cokernel.π_desc G.arrow (cokernel.π G'.arrow) h')).hom.app _ s)
    rw [hπ] at hf ⊢
    rw [← e, hf, map_zero]
  have : WellFoundedGT (∀ i, (V i).left.Opens) :=
    ⟨(Pi.wellFoundedLT (α := fun i ↦ (V i).left.Opensᵒᵈ)
      (hw := fun i ↦ ⟨(‹∀ i, NoetherianSpace (V i).left› i).wf⟩)).wf⟩
  exact ⟨StrictMono.wellFoundedGT (f := Φ) fun G G' h ↦
    lt_of_le_not_ge (hΦ' h.le) fun h' ↦ h.not_ge (hΦ h')⟩

/-- Quasi-compact étale schemes over a locally noetherian scheme are noetherian. -/
theorem isNoetherian_left [IsLocallyNoetherian X] (V : X.Etale) [CompactSpace V.left] :
    IsNoetherian V.left where
  __ := LocallyOfFiniteType.isLocallyNoetherian (Y := X) V.hom

/-- The combinations of a bounded number of inverse images of a section are the inverse images of
finitely many sections. -/
theorem exists_sections [IsLocallyNoetherian X] [Finite R] {U : X.Etale} [CompactSpace U.left]
    (e : F.obj.obj (op U)) (n : ℕ) : ∃ (ι : Type u) (_ : Finite ι) (V : ι → X.Etale)
      (_ : ∀ i, CompactSpace (V i).left) (t : ∀ i, F.obj.obj (op (V i))),
        ∀ {W : X.Etale} (S : Finset (W ⟶ U)) (_ : S.card ≤ n) (c : (W ⟶ U) → R),
          ∑ g ∈ S, c g • F.obj.map g.op e = 0 ∨
            ∃ (i : ι) (k : W ⟶ V i), ∑ g ∈ S, c g • F.obj.map g.op e = F.obj.map k.op (t i) := by
  classical
  induction n with
  | zero =>
    refine ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.rec, PEmpty.rec, fun S hS c ↦ Or.inl ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS), Finset.sum_empty]
  | succ n ih =>
    obtain ⟨ι, _, V, hV, t, h⟩ := ih
    have : QuasiCompact (X := U.left) (Y := X) U.hom := inferInstance
    let P (i : ι) : X.Etale := Etale.mk (pullback.fst U.hom (V i).hom ≫ U.hom)
    let p₁ (i : ι) : P i ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom (V i).hom) rfl
    let p₂ (i : ι) : P i ⟶ V i :=
      MorphismProperty.Over.homMk (pullback.snd U.hom (V i).hom) pullback.condition.symm
    refine ⟨R × Option ι, inferInstance, fun i ↦ i.2.elim U P, ?_, fun i ↦ ?_, fun {W} S hS c ↦ ?_⟩
    · rintro ⟨c, _ | i⟩
      · assumption
      · have := hV i
        exact QuasiCompact.compactSpace_of_compactSpace (Y := (V i).left)
          (pullback.snd U.hom (V i).hom)
    · obtain ⟨c, _ | i⟩ := i
      · exact c • e
      · exact c • F.obj.map (p₁ i).op e + F.obj.map (p₂ i).op (t i)
    · obtain rfl | ⟨g, hg⟩ := S.eq_empty_or_nonempty
      · exact Or.inl Finset.sum_empty
      rw [← Finset.add_sum_erase S _ hg]
      refine Or.inr ?_
      obtain h | ⟨i, k, h⟩ := h (S.erase g) (by rw [Finset.card_erase_of_mem hg]; omega) c
      · refine ⟨⟨c g, none⟩, g, ?_⟩
        rw [h, add_zero]
        exact (map_smul (F.obj.map g.op).hom _ _).symm
      · have w : g.left ≫ U.hom = k.left ≫ (V i).hom :=
          (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w k).symm
        let l : W ⟶ P i := MorphismProperty.Over.homMk (pullback.lift g.left k.left w) <|
          (pullback.lift_fst_assoc g.left k.left w U.hom).trans (MorphismProperty.Over.w g)
        have h₁ : l ≫ p₁ i = g := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ w)
        have h₂ : l ≫ p₂ i = k := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ w)
        refine ⟨⟨c g, some i⟩, l, ?_⟩
        rw [h]
        change _ = F.obj.map l.op (c g • F.obj.map (p₁ i).op e + F.obj.map (p₂ i).op (t i))
        rw [map_add, map_smul, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← F.obj.map_comp,
          ← F.obj.map_comp, ← op_comp, ← op_comp, h₁, h₂]

/-- A sheaf of modules over a finite ring is noetherian, if one section over a quasi-compact étale
scheme generates it. -/
theorem isNoetherianObject_of_mem_span [IsLocallyNoetherian X] [Finite R] {U : X.Etale}
    [CompactSpace U.left] (e : F.obj.obj (op U))
    (h : ∀ (W : X.Etale) (s : F.obj.obj (op W)) (w : W.left), ∃ (Z : X.Etale) (f : Z ⟶ W),
      w ∈ Set.range f.left ∧
        F.obj.map f.op s ∈ Submodule.span R (Set.range fun g : Z ⟶ U ↦ F.obj.map g.op e)) :
    IsNoetherianObject F := by
  classical
  obtain ⟨d, hd⟩ := exists_card_image_le U
  obtain ⟨ι, _, V, hV, t, ht⟩ := exists_sections e d
  have (i : ι) : NoetherianSpace (V i).left :=
    have := isNoetherian_left (V i)
    inferInstance
  refine isNoetherianObject_of_sections t fun W s w ↦ ?_
  obtain ⟨Z, f, ⟨z, rfl⟩, h⟩ := h W s w
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
  obtain ⟨Z', f', ⟨z', rfl⟩, h'⟩ := hd (c.support : Set (Z ⟶ U)) c.support.finite_toSet z
  have e₁ : ∑ g ∈ c.support.image (f' ≫ ·), (∑ k ∈ c.support with f' ≫ k = g, c k) •
      F.obj.map g.op e = F.obj.map (f' ≫ f).op s := by
    rw [Finset.sum_image' (h := fun g ↦ c g • F.obj.map (f' ≫ g).op e) fun g _ ↦ ?_]
    · rw [op_comp, F.obj.map_comp, ModuleCat.comp_apply, ← hc, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [map_smul, op_comp, F.obj.map_comp, ModuleCat.comp_apply]
    · rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]
  have h₁ := ht (c.support.image (f' ≫ ·)) (by
    rwa [← Set.ncard_coe_finset, Finset.coe_image]) fun g ↦ ∑ k ∈ c.support with f' ≫ k = g, c k
  rw [e₁] at h₁
  exact ⟨Z', f' ≫ f, ⟨z', rfl⟩, h₁⟩

variable (R) in
/-- The free sheaf of an étale scheme. -/
abbrev freeSheaf (U : X.Etale) : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  Sheaf.freeYoneda X.smallEtaleTopology U (ModuleCat.of R R)

/-- The section that generates the free sheaf of an étale scheme. -/
def freeSection (U : X.Etale) : (freeSheaf R U).obj.obj (op U) :=
  (Sheaf.freeYonedaHomEquiv (𝟙 (freeSheaf R U))).hom (1 : R)

/-- The morphism from the free sheaf of an étale scheme that a section defines. -/
def sectionHom {U : X.Etale} (s : F.obj.obj (op U)) : freeSheaf R U ⟶ F :=
  Sheaf.freeYonedaHomEquiv.symm (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ s))

theorem freeYonedaHomEquiv_hom {U : X.Etale} (f : freeSheaf R U ⟶ F) :
    (Sheaf.freeYonedaHomEquiv f).hom (1 : R) = f.hom.app (op U) (freeSection U) := by
  have h := (congrArg _ (Category.id_comp f).symm).trans
    ((sheafificationAdjunction X.smallEtaleTopology _).homEquiv_naturality_right
      (𝟙 (freeSheaf R U)) f)
  exact congr(($((congrArg Presheaf.freeYonedaHomEquiv h).trans
    (Presheaf.freeYonedaHomEquiv_comp _ _))).hom (1 : R))

@[simp]
theorem sectionHom_app_freeSection {U : X.Etale} (s : F.obj.obj (op U)) :
    (sectionHom s).hom.app (op U) (freeSection U) = s := by
  rw [← freeYonedaHomEquiv_hom, sectionHom, Equiv.apply_symm_apply]
  exact one_smul R s

/-- Morphisms from the free sheaf of an étale scheme are determined by one section. -/
theorem freeSheaf_hom_ext {U : X.Etale} {f g : freeSheaf R U ⟶ F}
    (h : f.hom.app (op U) (freeSection U) = g.hom.app (op U) (freeSection U)) : f = g := by
  refine Sheaf.freeYonedaHomEquiv.injective (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
  rw [freeYonedaHomEquiv_hom, freeYonedaHomEquiv_hom, h]

/-- Locally, the sections of the free sheaf of an étale scheme are combinations of the inverse
images of one section. -/
theorem exists_map_mem_span {U W : X.Etale} (s : (freeSheaf R U).obj.obj (op W)) (w : W.left) :
    ∃ (Z : X.Etale) (f : Z ⟶ W), w ∈ Set.range f.left ∧ (freeSheaf R U).obj.map f.op s ∈
      Submodule.span R (Set.range fun g : Z ⟶ U ↦
        (freeSheaf R U).obj.map g.op (freeSection U)) := by
  let P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R := Presheaf.freeYoneda U (ModuleCat.of R R)
  let ε : P ⟶ (freeSheaf R U).obj := toSheafify X.smallEtaleTopology P
  have hε : Presheaf.IsLocallySurjective X.smallEtaleTopology ε := inferInstance
  obtain ⟨Z, f, ⟨p, hp⟩, hw⟩ :=
    (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1 (hε.imageSieve_mem s) w
  refine ⟨Z, f, hw, ?_⟩
  rw [← hp]
  let ι {Z : X.Etale} (g : Z ⟶ U) : ModuleCat.of R R ⟶ P.obj (op Z) :=
    Sigma.ι (fun _ : Z ⟶ U ↦ ModuleCat.of R R) g
  let N : Submodule R (P.obj (op Z)) := Submodule.span R (Set.range fun g ↦ ι g (1 : R))
  have hN : p ∈ N := by
    have : ModuleCat.ofHom N.mkQ = 0 := Sigma.hom_ext _ _ fun g ↦ by
      ext
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨g, rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero N).1 congr(($this).hom p)
  have hι (g : Z ⟶ U) :
      ε.app _ (ι g (1 : R)) = (freeSheaf R U).obj.map g.op (freeSection U) := by
    have h₁ : freeSection U = ε.app (op U) (ι (𝟙 U) (1 : R)) :=
      congr(($((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} R)).homEquiv_id
        P)).app (op U) (ι (𝟙 U) (1 : R)))
    have h₂ : ι (𝟙 U) ≫ P.map g.op = ι g := by
      simp [P, ι]
    rw [h₁, ← NatTrans.naturality_apply]
    exact congr(ε.app (op Z) (($h₂).hom (1 : R))).symm
  simp only [← hι]
  rw [← Function.comp_def (ε.app (op Z)) fun g ↦ ι g (1 : R), Set.range_comp]
  exact Submodule.apply_mem_span_image_of_mem_span (ε.app (op Z)).hom hN

/-- The free sheaf of a quasi-compact étale scheme over a finite ring is noetherian. -/
instance [IsLocallyNoetherian X] [Finite R] (U : X.Etale) [CompactSpace U.left] :
    IsNoetherianObject (freeSheaf R U) :=
  isNoetherianObject_of_mem_span (freeSection U) fun _ ↦ exists_map_mem_span

/-- Morphisms of sheaves are equal, if they are equal on the sections over quasi-compact étale
schemes. -/
theorem hom_ext_of_compactSpace {G : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} {f g : F ⟶ G}
    (h : ∀ (U : X.Etale) [CompactSpace U.left] (s : F.obj.obj (op U)),
      f.hom.app (op U) s = g.hom.app (op U) s) : f = g := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    sub_eq_zero.1 (eq_zero_of_forall_mem fun w ↦ ?_))))
  obtain ⟨A, hA, hw, -⟩ := exists_isAffineOpen_mem_and_subset (X := W.unop.left) (x := w) (U := ⊤)
    trivial
  have : CompactSpace (openSubscheme W.unop A).left := isCompact_iff_compactSpace.1 hA.isCompact
  refine ⟨openSubscheme W.unop A, openInclusion W.unop A, ?_, ⟨w, hw⟩, rfl⟩
  rw [map_sub, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h, sub_self]

/-- The noetherian étale sheaves of modules over a finite ring separate the morphisms. -/
theorem isSeparating_isNoetherianObject [IsLocallyNoetherian X] [Finite R] :
    (isNoetherianObject (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} R))).IsSeparating := by
  refine fun F G f g h ↦ hom_ext_of_compactSpace fun U _ s ↦ ?_
  have := h _ (isNoetherianObject.prop_of_is (freeSheaf R U)) (sectionHom s)
  rw [← sectionHom_app_freeSection s]
  exact congr(($this).hom.app (op U) (freeSection U))

end EtaleDuality
