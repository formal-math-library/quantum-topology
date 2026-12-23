/-
Effective descent of affine morphisms along fppf covering sieves.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Chart
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.RelativeGluing

/-!
# Effective descent of affine morphisms

Affine morphisms form a stack for the fppf topology: descent data of affine schemes relative to a
covering sieve come from an affine scheme over the base. The base is covered by affine opens that
have a chart in the sieve, the solutions over them are unique, hence they glue.

## Main results

* `AlgebraicGeometry.SieveDescent.exists_hasChart`.
* `AlgebraicGeometry.SieveDescent.exists_solution`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.SieveDescent

variable {Y : Scheme.{u}} {R : Sieve Y}

/-- A chart restricts along a map of affine schemes. -/
theorem HasChart.precomp {T T' : Scheme.{u}} [IsAffine T] [IsAffine T'] {f : T ⟶ Y}
    (hf : HasChart R f) (g : T' ⟶ T) : HasChart R (g ≫ f) := by
  obtain ⟨W, π, _, _, _, _, hW⟩ := hf
  refine ⟨pullback g π, pullback.fst g π, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [pullback.condition_assoc]
  exact R.downward_closed hW _

set_option backward.isDefEq.respectTransparency.types false in
/-- Near every point an fppf covering sieve has a chart on an affine open. -/
theorem exists_hasChart (hR : R ∈ Scheme.fppfTopology Y) (y : Y) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ HasChart R V.1.ι := by
  have : (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} :
      MorphismProperty Scheme.{u}).ContainsIdentities :=
    ⟨fun X ↦ ⟨inferInstance, inferInstance⟩⟩
  have : Scheme.fppfPrecoverage.{u}.HasIsos :=
    inferInstanceAs (Scheme.precoverage
      (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})).HasIsos
  obtain ⟨P, hP, hPR⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR
  obtain ⟨𝒰, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.1 hP
  obtain ⟨hsurj, hprop⟩ := (Scheme.ofArrows_mem_precoverage_iff _).1 hP
  obtain ⟨j, u₀, rfl⟩ := hsurj y
  obtain ⟨hflat, hlfp⟩ := hprop j
  let U := 𝒰.X j
  let g : U ⟶ Y := 𝒰.f j
  obtain ⟨V₀, hV₀, hyV₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := g u₀) (U := ⊤) (Opens.mem_top _)
  obtain ⟨W, hW, huW, hWV₀⟩ :=
    exists_isAffineOpen_mem_and_subset (x := u₀) (U := g ⁻¹ᵁ V₀) hyV₀
  obtain ⟨r, hrW, hyr⟩ := hV₀.exists_basicOpen_le
    (V := ⟨g '' W, g.isOpenMap _ W.2⟩) ⟨g u₀, ⟨u₀, huW, rfl⟩⟩ hyV₀
  let W' : U.Opens := W ⊓ g ⁻¹ᵁ Y.basicOpen r
  have hW' : IsAffineOpen W' := by
    rw [show W' = U.basicOpen (g.appLE V₀ W hWV₀ r) from (Scheme.basicOpen_appLE _ _ _ _ _).symm]
    exact hW.basicOpen _
  refine ⟨⟨Y.basicOpen r, hV₀.basicOpen r⟩, hyr, W', g.resLE _ _ inf_le_right, hW',
    IsZariskiLocalAtSource.resLE (P := @Flat) _ hflat, ⟨fun v ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨w, hw, hwv⟩ := hrW v.2
    refine ⟨⟨w, hw, show g w ∈ Y.basicOpen r by rw [hwv]; exact v.2⟩, ?_⟩
    apply (Y.basicOpen r).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
    exact hwv
  · have : IsAffine W' := hW'
    have : IsAffine (Y.basicOpen r) := hV₀.basicOpen r
    infer_instance
  · rw [Scheme.Hom.resLE_comp_ι]
    exact R.downward_closed (hPR _ _ ⟨j⟩) _

variable {F : R.arrows.category ⥤ Scheme.{u}} {p : F ⟶ R.arrows.diagram}

/-- The restriction of a solution to `T' ⟶ T`, as compatible maps out of the data. -/
theorem Solution.existsUnique_map (hp : p.Equifibered) {T T' : Scheme.{u}} {f : T ⟶ Y}
    {f' : T' ⟶ Y} (S : Solution p f) (S' : Solution p f') (hf' : HasChart R f') (g : T' ⟶ T)
    (hg : g ≫ f = f') :
    ∃! n : S'.tot ⟶ S.tot, ∀ i a h,
      S'.map i a h ≫ n = S.map i (a ≫ g) (by rw [Category.assoc, hg, h]) :=
  S'.existsUnique_desc hp hf' (fun i a h ↦ S.map i (a ≫ g) (by rw [Category.assoc, hg, h]))
    fun _ _ _ ↦ (S.map_comp _ _ _).trans (S.map_congr (Category.assoc _ _ _).symm _ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- A map of solutions over `g : T' ⟶ T` is cartesian. -/
theorem Solution.isPullback_of_map {T T' : Scheme.{u}} {f : T ⟶ Y}
    {f' : T' ⟶ Y} (S : Solution p f) (S' : Solution p f') (hf' : HasChart R f') {g : T' ⟶ T}
    (hg : g ≫ f = f') {n : S'.tot ⟶ S.tot}
    (hn : ∀ i a h, S'.map i a h ≫ n = S.map i (a ≫ g) (by rw [Category.assoc, hg, h])) :
    IsPullback n S'.proj S.proj g := by
  obtain ⟨W, π, hWa, hπ₁, hπ₂, hπ₃, hW⟩ := hf'
  have hS := S.isPullback (obj (π ≫ f') hW) (π ≫ g) (by rw [Category.assoc, hg]; rfl)
  have hS' := S'.isPullback (obj (π ≫ f') hW) π rfl
  rw [← hn (obj (π ≫ f') hW) π rfl] at hS
  exact isPullback_of_flat_surjective
    (hom_ext_of_flat_surjective hS' (by rw [← Category.assoc, hS.w, ← Category.assoc,
      ← Category.assoc, hS'.w])) hS' hS

set_option backward.isDefEq.respectTransparency.types false in
/-- Descent of affine morphisms along fppf covering sieves is effective. -/
theorem exists_solution (hp : p.Equifibered) [∀ i, IsAffineHom (component p i)]
    (hR : R ∈ Scheme.fppfTopology Y) : Nonempty (Solution p (𝟙 Y)) := by
  let ι : Type u := {V : Y.affineOpens // HasChart R V.1.ι}
  let 𝒰 : Y.OpenCover :=
    { I₀ := ι
      X := fun V ↦ V.1.1
      f := fun V ↦ V.1.1.ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y ↦ ?_, fun _ ↦ inferInstance⟩
        obtain ⟨V, hy, hV⟩ := exists_hasChart hR y
        exact ⟨⟨V, hV⟩, ⟨y, hy⟩, rfl⟩ }
  let _ : Preorder 𝒰.I₀ := inferInstanceAs (Preorder ι)
  have hbasis : Opens.IsBasis (Set.range fun V : 𝒰.I₀ ↦ (𝒰.f V).opensRange) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U y hy
    obtain ⟨V₀, hy₀, hV₀⟩ := exists_hasChart hR y
    obtain ⟨V, hV, hyV, hVU⟩ :=
      exists_isAffineOpen_mem_and_subset (U := U ⊓ V₀.1) (x := y) ⟨hy, hy₀⟩
    have : IsAffine V := hV
    have : IsAffine V₀.1 := V₀.2
    refine ⟨_, ⟨⟨⟨V, hV⟩, ?_⟩, rfl⟩, ?_, ?_⟩
    · rw [← Y.homOfLE_ι (hVU.trans inf_le_right)]
      exact hV₀.precomp _
    · simpa [𝒰, Scheme.Opens.opensRange_ι] using hyV
    · simpa [𝒰, Scheme.Opens.opensRange_ι] using hVU.trans inf_le_left
  let _ : 𝒰.LocallyDirected :=
    .ofIsBasisOpensRange (fun {a b} ↦ by simp [𝒰, Scheme.Opens.opensRange_ι]) hbasis
  have : ∀ V : 𝒰.I₀, Nonempty (Solution p (𝒰.f V)) := fun V ↦
    have : IsAffine V.1.1 := V.1.2
    exists_solution_of_hasChart hp V.2
  let S : ∀ V : 𝒰.I₀, Solution p (𝒰.f V) := fun V ↦ (this V).some
  have hτ : ∀ {a b : 𝒰.I₀} (h : a ⟶ b), ∃! n : (S a).tot ⟶ (S b).tot, ∀ i g e,
      (S a).map i g e ≫ n =
        (S b).map i (g ≫ 𝒰.trans h) (by rw [Category.assoc, 𝒰.trans_map, e]) :=
    fun {a b} h ↦ (S b).existsUnique_map hp (S a) a.2 _ (𝒰.trans_map h)
  let τ {a b : 𝒰.I₀} (h : a ⟶ b) := (hτ h).exists.choose
  have τ_spec {a b : 𝒰.I₀} (h : a ⟶ b) (i : R.arrows.category) (g : i.obj.left ⟶ 𝒰.X a)
      (e : g ≫ 𝒰.f a = i.obj.hom) : (S a).map i g e ≫ τ h =
        (S b).map i (g ≫ 𝒰.trans h) (by rw [Category.assoc, 𝒰.trans_map, e]) :=
    (hτ h).exists.choose_spec i g e
  have hsq {a b : 𝒰.I₀} (h : a ⟶ b) :
      IsPullback (τ h) (S a).proj (S b).proj (𝒰.trans h) :=
    (S b).isPullback_of_map (S a) a.2 (𝒰.trans_map h) (τ_spec h)
  let d : 𝒰.RelativeGluingData :=
    { functor :=
        { obj := fun V ↦ (S V).tot
          map := fun h ↦ τ h
          map_id := fun a ↦ (hτ (𝟙 a)).unique (τ_spec _) fun i g e ↦ by
            rw [Category.comp_id]
            exact (S a).map_congr (by rw [Scheme.Cover.trans_id, Category.comp_id]) _ _
          map_comp := fun {a b c} h h' ↦ (hτ (h ≫ h')).unique (τ_spec _) fun i g e ↦ by
            rw [← Category.assoc, τ_spec h i g e, τ_spec h']
            exact (S c).map_congr (by rw [Scheme.Cover.trans_comp, Category.assoc]) _ _ }
      natTrans :=
        { app := fun V ↦ (S V).proj
          naturality := fun _ _ h ↦ (hsq h).w }
      equifibered := fun _ _ h ↦ hsq h }
  have : Quiver.IsThin 𝒰.I₀ := fun a b ↦ ⟨fun f g ↦ Subsingleton.elim (α := a ⟶ b) f g⟩
  have : Small.{u} 𝒰.I₀ := inferInstanceAs (Small.{u} ι)
  have haff : IsAffineHom d.toBase := IsZariskiLocalAtTarget.of_openCover 𝒰 fun V ↦ by
    have hsq := (d.isPullback_natTrans_ι_toBase V).flip
    have : IsAffineHom (d.natTrans.app V) := (S V).isAffineHom
    have : IsAffineHom (hsq.isoPullback.inv ≫ d.natTrans.app V) := inferInstance
    exact (congrArg (fun f ↦ IsAffineHom f) hsq.isoPullback_inv_snd).mp this
  -- the part of each member over each chart
  let iV (i : R.arrows.category) (V : 𝒰.I₀) : R.arrows.category :=
    obj (pullback.fst i.obj.hom (𝒰.f V) ≫ i.obj.hom) (R.downward_closed i.property _)
  let eV (i : R.arrows.category) (V : 𝒰.I₀) : iV i V ⟶ i :=
    homMk (pullback.fst i.obj.hom (𝒰.f V)) rfl
  let mV (i : R.arrows.category) (V : 𝒰.I₀) : F.obj (iV i V) ⟶ d.glued :=
    (S V).map (iV i V) (pullback.snd i.obj.hom (𝒰.f V)) pullback.condition.symm ≫
      d.cover.f V
  have key : ∀ i : R.arrows.category, ∃ m : F.obj i ⟶ d.glued,
      ∀ V, F.map (eV i V) ≫ m = mV i V := by
    intro i
    let uV {a b : 𝒰.I₀} (h : a ⟶ b) : iV i a ⟶ iV i b :=
      homMk (pullback.map i.obj.hom (𝒰.f a) i.obj.hom (𝒰.f b) (𝟙 _) (𝒰.trans h) (𝟙 _)
        (by simp) (by simp)) (by
          change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _ ≫ _
          rw [pullback.lift_fst_assoc, Category.comp_id])
    let iso (V : 𝒰.I₀) : F.obj (iV i V) ≅
        pullback (component p i) (pullback.fst i.obj.hom (𝒰.f V)) :=
      (isPullback_component hp (eV i V)).isoPullback
    have hiso (V : 𝒰.I₀) : (iso V).hom ≫ pullback.fst _ _ = F.map (eV i V) :=
      (isPullback_component hp (eV i V)).isoPullback_hom_fst
    have hiso' (V : 𝒰.I₀) : (iso V).hom ≫ pullback.snd _ _ = component p (iV i V) :=
      (isPullback_component hp (eV i V)).isoPullback_hom_snd
    have hcomp {a b : 𝒰.I₀} (h : a ⟶ b) :
        pullback.map (component p i) (pullback.fst i.obj.hom (𝒰.f a)) (component p i)
            (pullback.fst i.obj.hom (𝒰.f b)) (𝟙 _) (uV h).hom.left (𝟙 _) (by simp)
            ((Category.comp_id _).trans
              (((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm)) ≫
          (iso b).inv ≫ mV i b = (iso a).inv ≫ mV i a := by
      have hu : (iso a).hom ≫ pullback.map (component p i) (pullback.fst i.obj.hom (𝒰.f a))
            (component p i) (pullback.fst i.obj.hom (𝒰.f b)) (𝟙 _) (uV h).hom.left (𝟙 _)
            (by simp) ((Category.comp_id _).trans
              (((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm)) =
          F.map (uV h) ≫ (iso b).hom := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, hiso, hiso,
            ← F.map_comp]
          exact congrArg F.map (hom_ext ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm)
        · rw [Category.assoc, pullback.lift_snd, reassoc_of% hiso' a, Category.assoc, hiso']
          exact (component_naturality p (uV h)).symm
      rw [← cancel_epi (iso a).hom, reassoc_of% hu, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
      calc F.map (uV h) ≫ mV i b
          = (F.map (uV h) ≫ (S b).map (iV i b) _ pullback.condition.symm) ≫ d.cover.f b :=
            (Category.assoc _ _ _).symm
        _ = ((S a).map (iV i a) _ pullback.condition.symm ≫ τ h) ≫ d.cover.f b :=
            congrArg (· ≫ _) (((S b).map_comp (uV h) _ _).trans
              (((S b).map_congr (pullback.lift_snd _ _ _) _ _).trans (τ_spec h _ _ _).symm))
        _ = mV i a := (Category.assoc _ _ _).trans (congrArg _ (Scheme.Cover.trans_map d.cover h))
    refine ⟨Scheme.OpenCover.glueMorphismsOfLocallyDirected
      ((𝒰.pullback₁ i.obj.hom).pullback₁ (component p i)) (fun V ↦ (iso V).inv ≫ mV i V)
      (fun {a b} h ↦ hcomp h), fun V ↦ ?_⟩
    rw [← hiso V, Category.assoc]
    refine (congrArg ((iso V).hom ≫ ·) (Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
      ((𝒰.pullback₁ i.obj.hom).pullback₁ (component p i)) (fun V ↦ (iso V).inv ≫ mV i V)
      (fun {a b} h ↦ hcomp h) V)).trans ?_
    exact Iso.hom_inv_id_assoc _ _
  choose m hm using key
  have hpb : ∀ i, IsPullback (m i) (component p i) d.toBase i.obj.hom := fun i ↦ by
    refine (Scheme.isPullback_of_openCover _ _ _ _ (𝒰.pullback₁ i.obj.hom) fun V ↦ ?_).flip
    have h := ((S V).isPullback (iV i V) (pullback.snd i.obj.hom (𝒰.f V))
      pullback.condition.symm).paste_horiz (d.isPullback_natTrans_ι_toBase V).flip
    refine h.flip.of_iso (isPullback_component hp (eV i V)).isoPullback (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans
        (isPullback_component hp (eV i V)).isoPullback_hom_snd.symm
    · refine ((Category.comp_id _).trans (hm i V).symm).trans ?_
      exact (congrArg (· ≫ m i)
        (isPullback_component hp (eV i V)).isoPullback_hom_fst.symm).trans (Category.assoc _ _ _)
    · exact (Category.comp_id _).trans
        (pullback.condition.symm.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨⟨d.glued, d.toBase, haff, fun i _ _ ↦ m i, fun {i j} a _ _ ↦ ?_, fun i g h ↦ ?_⟩⟩
  · refine Scheme.Cover.hom_ext ((𝒰.pullback₁ i.obj.hom).pullback₁ (component p i)) _ _ fun V ↦ ?_
    refine (cancel_epi (isPullback_component hp (eV i V)).isoPullback.hom).1 ?_
    change _ ≫ pullback.fst _ _ ≫ _ = _ ≫ pullback.fst _ _ ≫ _
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_fst_assoc, hm,
      ← F.map_comp_assoc]
    let u : iV i V ⟶ iV j V :=
      homMk (pullback.map _ _ _ _ a.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp)) (by
        change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _ ≫ _
        rw [pullback.lift_fst_assoc, Category.assoc]
        exact congrArg _ (Over.w a.hom))
    rw [show eV i V ≫ a = u ≫ eV j V from hom_ext (pullback.lift_fst _ _ _).symm,
      F.map_comp_assoc, hm]
    dsimp only [mV]
    rw [← Category.assoc, (S V).map_comp u]
    exact congrArg (· ≫ d.cover.f V) ((S V).map_congr (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.comp_id]) _ _)
  · rw [Category.comp_id] at h
    exact h ▸ hpb i

end AlgebraicGeometry.SieveDescent
