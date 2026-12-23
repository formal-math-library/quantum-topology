import Canon.DerivedGeometry.SheafValues
import Canon.InfinityCat.CoCartesianSections.Sanity
import Canon.InfinityFoundations.MappingSpace.Sanity
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnitMaps
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.FurtherTheory.DerivedGeometry.Sheaves.LaxSection
import Canon.Lemmas.InfinityCat.EquivalenceSliceVertices
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.FurtherNotions.CoherentEdges
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Checks of the values of sheaves and of the maps out of an object

* A map to `mapsFromGround σ` is a map `b` to the base with a family of maps from `1` to `σ b`, so
  this is the fibre product of the base and the slice under `1`, and its fibre over `b` is the space
  of maps from `1` to `σ b`.  In an infinity-category it is a left fibration, and for the identity
  the slice under `1`.
* In the nerve of a preorder the maps out of `1` lead to the elements above `1`: in the natural
  numbers to all but zero.
* The object `1` of the modules over the dg points of the point is the ring `k`.  Over the identity
  of `k` the maps from it to a module `M` over `k` are the cycles of degree zero of `M`, so its maps
  to itself are the elements of `k`.
* The values of a sheaf are a coCartesian section of the modules over the dg points, and each such
  section is that of exactly one sheaf; a section that does not respect base change is none.
* At a point the value is the evaluation of the sheaf.  The values of the structure sheaf are the
  algebras of the points, and those of a pullback are the values at the images.  The two points of a
  doubled point give some sheaf two different values.
* The values of a sheaf on the point are a family of modules over the dg algebras.  Its module over
  `k` may be any one, and fixes the sheaf up to equivalence.
-/

namespace DerivedGeometry.SheafValuesSanity

universe u

open CategoryTheory hiding yonedaEquiv yonedaEquiv_comp yonedaEquiv_naturality
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat (altSlice homVertexEquiv vertex_mem_fibre_iff NFin)
open InfinityCat.CoCartesianSectionsSanity (coCartesianSectionsEval_vertex
  vertex_mem_coCartesianSections_iff)

/-! ### Maps out of an object -/

section Slice

variable {C Z Z' : SSet.{u}} {s : C _⦋0⦌}

/-- The family of maps out of `s` that a map to the slice under `s` gives. -/
noncomputable def arrows (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) : Z ⊗ Δ[1] ⟶ C :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ▷ Δ[1] ≫
    coconeSpaceCylinder (f ≫ inv (coconeSpaceToAltSlice _))

/-- Restriction restricts the family. -/
theorem arrows_comp (i : Z' ⟶ Z) (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    arrows (i ≫ f) = i ▷ Δ[1] ≫ arrows f := by
  rw [arrows, arrows, Category.assoc, coconeSpaceCylinder_comp, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  rfl

/-- The family goes from `s` to the objects of the slice. -/
theorem arrows_ends (f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C)) :
    ι₀ ≫ arrows f = SSet.const s ∧ ι₁ ≫ arrows f = f ≫ altSlice.forget _ := by
  constructor
  · rw [arrows, ι₀_comp_assoc, ι₀_coconeSpaceCylinder, lift_fst_assoc, comp_const]
  · rw [arrows, ι₁_comp_assoc, ι₁_coconeSpaceCylinder, lift_snd_assoc, Category.id_comp,
      Category.assoc, ← coconeSpaceToAltSlice_comp_proj, IsIso.inv_hom_id_assoc]

/-- Every family of maps out of `s` is that of exactly one map to the slice. -/
theorem existsUnique_arrows (h : Z ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = SSet.const s) :
    ∃! f : Z ⟶ altSlice (SSet.const s : Δ[0] ⟶ C), arrows f = h := by
  have hl (G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ C) : snd Δ[0] Z ▷ Δ[1] ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ▷ Δ[1] ≫ G = G := by
    rw [← comp_whiskerRight_assoc, comp_lift, Category.comp_id]
    exact (congrArg (fun t => t ▷ Δ[1] ≫ G) (CartesianMonoidalCategory.hom_ext _ (𝟙 _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (lift_snd _ _))).trans
        (by rw [id_whiskerRight, Category.id_comp])
  obtain ⟨g, hg, hg'⟩ := exists_coconeSpaceCylinder_eq (p := (SSet.const s : Δ[0] ⟶ C))
    (snd Δ[0] Z ▷ Δ[1] ≫ h) (ι₁ ≫ h) (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
    (by rw [ι₁_comp_assoc])
  refine ⟨g ≫ coconeSpaceToAltSlice _, ?_, fun f hf => ?_⟩
  · beta_reduce
    rw [arrows, Category.assoc, IsIso.hom_inv_id, Category.comp_id, hg, ← comp_whiskerRight_assoc,
      lift_snd, id_whiskerRight, Category.id_comp]
  · rw [← IsIso.comp_inv_eq]
    refine coconeSpace_hom_ext_cylinder ?_ ?_
    · rw [hg, ← hf, arrows, hl]
    · rw [hg', ← hf, (arrows_ends f).2, Category.assoc, ← coconeSpaceToAltSlice_comp_proj,
        IsIso.inv_hom_id_assoc]

end Slice

section Maps

variable {B C Z Z' : SSet.{u}} [One (C _⦋0⦌)] (σ : B ⟶ C)

/-- The family of maps out of `1` that a map to `mapsFromGround σ` gives. -/
noncomputable def family (f : Z ⟶ (mapsFromGround σ).left) : Z ⊗ Δ[1] ⟶ C :=
  commaCylinder f

/-- It goes from `1` to the objects of `σ`. -/
theorem family_ends (f : Z ⟶ (mapsFromGround σ).left) :
    ι₀ ≫ family σ f = SSet.const 1 ∧ ι₁ ≫ family σ f = (f ≫ (mapsFromGround σ).hom) ≫ σ := by
  refine ⟨(ι₀_commaCylinder f).trans ?_, (ι₁_commaCylinder f).trans ?_⟩
  · rw [comp_const, comp_const]
    exact comp_const _ _
  · exact ((Category.assoc _ _ _).trans (f ≫= Category.assoc _ _ _)).symm

/-- Restriction restricts the family. -/
theorem family_comp (i : Z' ⟶ Z) (f : Z ⟶ (mapsFromGround σ).left) :
    family σ (i ≫ f) = i ▷ Δ[1] ≫ family σ f :=
  commaCylinder_comp i f

/-- A map `b` to the base with a family of maps from `1` to the objects `σ b` is a map to
`mapsFromGround σ`. -/
theorem existsUnique_lift (b : Z ⟶ B) (h : Z ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = SSet.const 1)
    (h₁ : ι₁ ≫ h = b ≫ σ) :
    ∃! f : Z ⟶ (mapsFromGround σ).left, f ≫ (mapsFromGround σ).hom = b ∧ family σ f = h := by
  obtain ⟨f, hf, hf'⟩ := exists_commaCylinder_eq (p := (SSet.const 1 : Δ[0] ⟶ C)) (q := σ)
    (lift (stdSimplex.isTerminalObj₀.from _) b) h (by rw [h₀, comp_const, comp_const])
    (by rw [h₁, lift_snd_assoc])
  have hb : f ≫ (mapsFromGround σ).hom = b :=
    (Category.assoc _ _ _).symm.trans ((hf' =≫ _).trans (lift_snd _ _))
  refine ⟨f, ⟨hb, hf⟩, fun g hg => comma_hom_ext (hg.2.trans hf.symm) ?_⟩
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (Category.assoc _ _ _).trans (hg.1.trans (hb.symm.trans (Category.assoc _ _ _).symm))

/-- This is the fibre product of `B` and the slice under `1`. -/
theorem exists_iso_pullback :
    ∃ e : (mapsFromGround σ).left ≅
        Limits.pullback (altSlice.forget (SSet.const 1 : Δ[0] ⟶ C)) σ,
      e.hom ≫ Limits.pullback.snd _ _ = (mapsFromGround σ).hom := by
  let q := altSlice.forget (SSet.const 1 : Δ[0] ⟶ C)
  obtain ⟨h₀, h₁⟩ := family_ends σ (𝟙 _)
  obtain ⟨g, hg, -⟩ := existsUnique_arrows (family σ (𝟙 _)) h₀
  have hg' : g ≫ q = (mapsFromGround σ).hom ≫ σ := by
    rw [← (arrows_ends g).2, hg, h₁, Category.id_comp]
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := existsUnique_lift σ (Limits.pullback.snd q σ)
    (arrows (Limits.pullback.fst q σ)) (arrows_ends _).1
    ((arrows_ends _).2.trans Limits.pullback.condition)
  refine ⟨⟨Limits.pullback.lift g _ hg', f, ?_, Limits.pullback.hom_ext ?_ ?_⟩,
    Limits.pullback.lift_snd _ _ _⟩
  · refine (existsUnique_lift σ (mapsFromGround σ).hom _ h₀
      (h₁.trans (Category.id_comp _ =≫ σ))).unique ⟨?_, ?_⟩ ⟨Category.id_comp _, rfl⟩
    · rw [Category.assoc, hf, Limits.pullback.lift_snd]
    · rw [family_comp, hf', ← arrows_comp, Limits.pullback.lift_fst, hg]
  · refine (existsUnique_arrows (arrows (Limits.pullback.fst q σ)) (arrows_ends _).1).unique ?_
      (congrArg arrows (Category.id_comp _))
    rw [Category.assoc, Limits.pullback.lift_fst, arrows_comp, hg, ← family_comp,
      Category.comp_id, hf']
  · rw [Category.assoc, Limits.pullback.lift_snd, hf, Category.id_comp]

/-- In an infinity-category the maps out of `1` form a left fibration. -/
theorem leftFibrations_mapsFromGround [Quasicategory C] : leftFibrations (mapsFromGround σ).hom :=
  leftFibrations_comma_const_snd 1 σ

/-- For the identity they are the slice under `1`. -/
theorem exists_iso_altSlice :
    ∃ e : (mapsFromGround (𝟙 C)).left ≅ altSlice (SSet.const 1 : Δ[0] ⟶ C),
      e.hom ≫ altSlice.forget _ = (mapsFromGround (𝟙 C)).hom := by
  let q := altSlice.forget (SSet.const 1 : Δ[0] ⟶ C)
  obtain ⟨e, he⟩ := exists_iso_pullback (𝟙 C)
  have := Limits.pullback_fst_iso_of_right_iso q (𝟙 C)
  refine ⟨e ≪≫ asIso (Limits.pullback.fst q (𝟙 C)), (Category.assoc _ _ _).trans ?_⟩
  exact (e.hom ≫= Limits.pullback.condition.trans (Category.comp_id _)).trans he

/-- The point has one vertex. -/
theorem eq_vertex (v w : (Δ[0] : SSet.{u}) _⦋0⦌) : v = w :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The start of an edge, read on the interval. -/
theorem app_zero {X : SSet.{u}} (e : X _⦋1⦌) :
    (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 0) = X.δ 1 e := by
  refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op e) ?_
  ext i
  fin_cases i
  rfl

/-- The end of an edge, read on the interval. -/
theorem app_one {X : SSet.{u}} (e : X _⦋1⦌) :
    (yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) = X.δ 0 e := by
  refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op e) ?_
  ext i
  fin_cases i
  rfl

/-- The interval over the point. -/
noncomputable def interval : Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)

/-- The ends of the edge of a family over the point. -/
theorem interval_ends {X : SSet.{u}} (F : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    X.δ 1 (yonedaEquiv (interval ≫ F)) = (ι₀ ≫ F).app _ v ∧
      X.δ 0 (yonedaEquiv (interval ≫ F)) = (ι₁ ≫ F).app _ v := by
  rw [← app_zero, ← app_one, Equiv.symm_apply_apply]
  exact ⟨congrArg (F.app (op ⦋0⦌)) (Prod.ext (eq_vertex _ _) (InfinityCat.const_app_zero _ v).symm),
    congrArg (F.app (op ⦋0⦌)) (Prod.ext (eq_vertex _ _) (InfinityCat.const_app_zero _ v).symm)⟩

/-- The edge out of `1` of a vertex of `mapsFromGround σ`. -/
noncomputable def edge (x : (mapsFromGround σ).left _⦋0⦌) : C _⦋1⦌ :=
  yonedaEquiv (interval ≫ family σ (yonedaEquiv.symm x))

/-- It goes from `1` to the object over which the vertex lies. -/
theorem edge_ends (x : (mapsFromGround σ).left _⦋0⦌) :
    C.δ 1 (edge σ x) = 1 ∧ C.δ 0 (edge σ x) = σ.app _ ((mapsFromGround σ).hom.app _ x) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨h₀, h₁⟩ := interval_ends (family σ (yonedaEquiv.symm x)) v
  rw [(family_ends σ _).1] at h₀
  rw [(family_ends σ _).2] at h₁
  refine ⟨h₀.trans (InfinityCat.const_app_zero _ _), h₁.trans
    (congrArg (fun y => σ.app (op ⦋0⦌) ((mapsFromGround σ).hom.app (op ⦋0⦌) y)) ?_)⟩
  exact (congrArg ((yonedaEquiv.symm x).app _) (eq_vertex _ _)).trans
    (yonedaEquiv.apply_symm_apply x)

/-- The vertices over `b` are the edges from `1` to `σ b`. -/
theorem existsUnique_over (b : B _⦋0⦌) (e : Edge 1 (σ.app _ b)) :
    ∃! x, (mapsFromGround σ).hom.app (op ⦋0⦌) x = b ∧ edge σ x = e.edge := by
  have h₀ : ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm e.edge = SSet.const 1 := by
    rw [ι₀_snd_assoc, const_comp, app_zero, e.src_eq]
  have h₁ : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] ≫ yonedaEquiv.symm e.edge = SSet.const b ≫ σ := by
    rw [ι₁_snd_assoc, const_comp, const_comp, app_one, e.tgt_eq]
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := existsUnique_lift σ (SSet.const b) _ h₀ h₁
  refine ⟨yonedaEquiv f, ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [← yonedaEquiv_comp, hf, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  · rw [edge, Equiv.symm_apply_apply, hf', ← Category.assoc, interval, lift_snd, Category.id_comp,
      Equiv.apply_symm_apply]
  · rw [← hu (yonedaEquiv.symm x) ⟨?_, ?_⟩, Equiv.apply_symm_apply]
    · rw [← hx.1, ← yonedaEquiv_symm_zero, yonedaEquiv_symm_comp]
    · rw [← hx.2, edge, Equiv.symm_apply_apply, ← Category.assoc]
      have : snd (Δ[0] : SSet.{u}) Δ[1] ≫ interval = 𝟙 _ :=
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by rw [interval, Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
      rw [this, Category.id_comp]

/-- There is a vertex over `b` exactly when there is an edge from `1` to `σ b`. -/
theorem exists_over_iff (b : B _⦋0⦌) :
    (∃ x, (mapsFromGround σ).hom.app (op ⦋0⦌) x = b) ↔ Nonempty (Edge 1 (σ.app _ b)) := by
  refine ⟨?_, fun ⟨e⟩ => (existsUnique_over σ b e).exists.imp fun _ h => h.1⟩
  rintro ⟨x, rfl⟩
  exact ⟨.mk (edge σ x) (edge_ends σ x).1 (edge_ends σ x).2⟩

/-- The fibre over `b` is the space of maps from `1` to `σ b`. -/
theorem nonempty_iso_mapSpace (b : B _⦋0⦌) :
    Nonempty (Limits.pullback (mapsFromGround σ).hom (SSet.const b : Δ[0] ⟶ B) ≅
      SSet.mapSpace C 1 (σ.app _ b)) := by
  obtain ⟨e, -⟩ := InfinityFoundations.MappingSpaceSanity.exists_iso_fatSliceUnderFibre
    (1 : C _⦋0⦌) (σ.app _ b)
  obtain ⟨i, hi⟩ := exists_iso_pullback σ
  have := Limits.pullback.map_isIso (mapsFromGround σ).hom (SSet.const b : Δ[0] ⟶ B)
    (Limits.pullback.snd _ _) (SSet.const b) i.hom (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hi.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨@asIso _ _ _ _ _ this ≪≫ Limits.pullbackLeftPullbackSndIso _ σ _ ≪≫
    Limits.pullback.congrHom rfl (SSet.const_comp _ _) ≪≫ e⟩

/-- Over a single object `c` the vertices are the edges from `1` to `c`. -/
theorem exists_equiv_edge (c : C _⦋0⦌) :
    ∃ φ : (mapsFromGround (SSet.const c : Δ[0] ⟶ C)).left _⦋0⦌ ≃ Edge 1 c,
      ∀ x, (φ x).edge = edge _ x := by
  let σ : Δ[0] ⟶ C := SSet.const c
  have hc (v) : σ.app _ v = c := InfinityCat.const_app_zero _ _
  refine ⟨.ofBijective (fun x => .mk (edge σ x) (edge_ends σ x).1
    ((edge_ends σ x).2.trans (hc _))) ⟨fun x y h => ?_, fun e => ?_⟩, fun _ => rfl⟩
  · exact (existsUnique_over σ _ (.mk _ (edge_ends σ y).1 (edge_ends σ y).2)).unique
      ⟨eq_vertex _ _, congrArg Edge.edge h⟩ ⟨rfl, rfl⟩
  · obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_over σ (stdSimplex.obj₀Equiv.symm 0)
      (.mk e.edge e.src_eq (e.tgt_eq.trans (hc _).symm))
    exact ⟨x, Edge.ext hx⟩

/-- In the nerve of a preorder the maps out of `1` lead to the elements above `1`. -/
theorem exists_over_nerve_iff {P : Type u} [Preorder P] [One ((nerve P) _⦋0⦌)] (F : B ⟶ nerve P)
    (b : B _⦋0⦌) : (∃ x, (mapsFromGround F).hom.app (op ⦋0⦌) x = b) ↔
      nerveEquiv (1 : (nerve P) _⦋0⦌) ≤ nerveEquiv (F.app _ b) := by
  rw [exists_over_iff]
  exact ⟨fun ⟨e⟩ => leOfHom (nerve.homEquiv e), fun h => ⟨nerve.homEquiv.symm (homOfLE h)⟩⟩

/-- In the nerve of the natural numbers there is a map from the number one to every number but
zero. -/
theorem exists_over_nat_iff (n : ℕ) :
    letI : One ((nerve ℕ) _⦋0⦌) := ⟨nerveEquiv.symm 1⟩
    (∃ x, (mapsFromGround (𝟙 (nerve ℕ))).hom.app (op ⦋0⦌) x = nerveEquiv.symm n) ↔ n ≠ 0 := by
  let : One ((nerve ℕ) _⦋0⦌) := ⟨nerveEquiv.symm 1⟩
  exact (exists_over_nerve_iff (𝟙 (nerve ℕ)) _).trans Nat.one_le_iff_ne_zero

end Maps


/-! ### Values of sheaves -/

/-- The dg points of the point are the dg algebras. -/
theorem isIso_algebra {k : Type u} [CommRing k] :
    IsIso (Prestack.dgPoints.algebra (Prestack.point k)) :=
  ⟨Subcomplex.lift (lift (toAnimated k) (𝟙 _)) (by rintro d _ ⟨R, rfl⟩; rfl), by
    rw [← cancel_mono (Prestack.dgPoints _).ι]
    ext d x
    exacts [x.2.symm, rfl], rfl⟩

section Values

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}
  (s : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The values form a section of the modules over the dg points. -/
theorem values_proj : Prestack.values s ≫ Prestack.modulesOverPoints.proj Y = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (Subcomplex.lift_ι _ _)).trans (lift_fst _ _))

/-- Their modules are those of the section that the sheaf is. -/
theorem values_module : Prestack.values s ≫ Prestack.modulesOverPoints.module Y =
    (homVertexEquiv _ _).symm s.1.1.1 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snd _ _) (Subcomplex.lift_ι _ _)).trans (lift_snd _ _))

/-- The module at a point is the value of the section there. -/
theorem values_eval (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.modulesOverPoints.module Y).app _ ((Prestack.values s).app _ y) =
      (InfinityCat.coCartesianSectionsEval (moduleFamilyProj k)
        (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) y).app _ s.1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (values_module s) (op ⦋0⦌)) y).trans
    (coCartesianSectionsEval_vertex (moduleFamilyProj k) (Prestack.dgPoints.algebra Y ▷ NFin) y
      s.1).symm

/-- This is the evaluation of the sheaf at the point. -/
theorem values_evaluation (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.modulesOverPoints.module Y).app _ ((Prestack.values s).app _ y) =
      ((Prestack.evaluation Y y).app _ s.1).1 := by
  have h : Prestack.evaluation Y y ≫ (Mod _).ι = InfinityCat.coCartesianSectionsEval
      (moduleFamilyProj k) (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) y := Subcomplex.lift_ι _ _
  rw [values_eval, ← h]
  rfl

/-- Every map of points goes to a base change. -/
theorem values_edge (e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
      ((Prestack.values s ≫ Prestack.modulesOverPoints.module Y).app _ e) := by
  rw [values_module]
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 s.1.2.2 e

omit s in
/-- Every coCartesian section of the modules over the points is that of exactly one sheaf. -/
theorem existsUnique_values
    (t : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ Prestack.modulesOverPoints Y)
    (ht : t ≫ Prestack.modulesOverPoints.proj Y = 𝟙 _)
    (h : ∀ e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌,
      InfinityCat.IsCoCartesianEdge (moduleFamilyProj k)
        ((Prestack.modulesOverPoints.module Y).app _ (t.app _ e))) :
    ∃! s : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, Prestack.values s = t := by
  have hw : (t ≫ Prestack.modulesOverPoints.module Y) ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) ≫ Prestack.dgPoints.algebra Y ▷ NFin := by
    rw [Category.assoc, (Prestack.isPullback_modulesOverPoints Y).w, ← Category.assoc, ht,
      Category.id_comp, lift_whiskerRight, Category.id_comp]
  have hm := (vertex_mem_coCartesianSections_iff (moduleFamilyProj k)
    (Prestack.dgPoints.algebra Y ▷ NFin) (t ≫ Prestack.modulesOverPoints.module Y) _).2 ⟨hw, h⟩
  have hu (s s' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (e : (homVertexEquiv _ _).symm s.1.1.1 = (homVertexEquiv _ _).symm s'.1.1.1) : s = s' :=
    Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective e)
      (((vertex_mem_fibre_iff _ _ _).1 s.2).trans ((vertex_mem_fibre_iff _ _ _).1 s'.2).symm)))
  let s₀ : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ := ⟨⟨_, hm⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
  have h₀ : (homVertexEquiv _ _).symm s₀.1.1.1 = t ≫ Prestack.modulesOverPoints.module Y :=
    Equiv.symm_apply_apply _ _
  refine ⟨s₀, (Prestack.isPullback_modulesOverPoints Y).hom_ext ((values_module s₀).trans h₀)
    ((values_proj s₀).trans ht.symm), fun s hs => hu _ _ ?_⟩
  rw [h₀, ← values_module, hs]

omit s in
/-- The values of a sheaf on the point are a family of single modules over the dg algebras. -/
theorem existsUnique_values_point (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    ∃! t : DGAlgebra k ⟶ moduleFamily k, Prestack.dgPoints.algebra _ ≫ t =
      Prestack.values s ≫ Prestack.modulesOverPoints.module _ ∧
        t ≫ moduleFamilyProj k = lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Prestack.dgPoints.algebra (Prestack.point k) := ⟨_, rfl⟩
  have : IsIso q := hq ▸ isIso_algebra
  rw [← hq]
  refine ⟨inv q ≫ Prestack.values s ≫ _, ⟨IsIso.hom_inv_id_assoc _ _, ?_⟩, fun t ht => ?_⟩
  · rw [← cancel_epi q, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc,
      (Prestack.isPullback_modulesOverPoints (Prestack.point k)).w, ← Category.assoc, values_proj,
      Category.id_comp, comp_lift, Category.comp_id, SSet.comp_const, hq]
  · rw [← cancel_epi q, ht.1, IsIso.hom_inv_id_assoc]

omit s in
/-- On the point the values at `k` of the sheaves are all modules over `k`, and sheaves with the
same value there are equivalent. -/
theorem exists_values_eq :
    ∃ y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra _).app _ y = algebraVertex (groundSemifree k) ∧
        (∀ M, (Prestack.modulesOverPoints.proj (Prestack.point k)).app (op ⦋0⦌) M = y →
          ∃ s, (Prestack.values s).app _ y = M) ∧
        ∀ s s' : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌,
          (Prestack.values s).app _ y = (Prestack.values s').app _ y →
            ∃ e : Edge s s', InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  have h := Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) _ ((Prestack.isStronglyInitial_dgPoint_iff _
      Prestack.trivialFibrations_point y).1 (isStronglyInitial_groundSemifree k))
  have hf : trivialFibrations (InfinityCat.fibreMap (Prestack.evaluation _ y)
      (Prestack.evaluation_proj _ y) (NFin.pt.{u + 1} 1)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (InfinityCat.isPullback_fibreMap_ι _ _ _) h
  refine ⟨y, rfl, fun M hM => ?_, fun s s' hs => ?_⟩
  · have hM' : M.1.1 = y := hM
    obtain ⟨g, hg⟩ := exists_section_of_trivialFibrations hf
    let m : (InfinityCat.underlying (modProj ((Prestack.dgPoints.algebra _).app _ y)) :
        SSet.{u + 1}) _⦋0⦌ := ⟨⟨M.1.2, (vertex_mem_fibre_iff _ _ _).2 (hM' ▸ M.2.1.symm)⟩,
      (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff (moduleFamilyToNFin k) _ _).1 M.2.2)⟩
    have hm := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) m
    refine ⟨g.app _ m, Subtype.ext (Prod.ext hM'.symm ?_)⟩
    exact (values_evaluation _ y).trans (congrArg (fun m => m.1.1) hm)
  · refine InfinityCat.exists_isInvertibleEdge_of_trivialFibrations hf s s'
      (Subtype.ext (Subtype.ext ?_))
    exact (values_evaluation s y).symm.trans ((congrArg _ hs).trans (values_evaluation s' y))

omit s in
/-- A section that does not respect base change is not that of a sheaf. -/
theorem exists_ne_values :
    ∃ t : (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}) ⟶ Prestack.modulesOverPoints _,
      t ≫ Prestack.modulesOverPoints.proj _ = 𝟙 _ ∧ ∀ s, Prestack.values s ≠ t := by
  obtain ⟨t, h₁, h₂, e, he⟩ := FurtherTheory.exists_section_not_isCoCartesianEdge
  have hP := Prestack.isPullback_modulesOverPoints (Prestack.point ℚ)
  have hw : (Prestack.dgPoints.algebra _ ≫ t) ≫ moduleFamilyProj ℚ = 𝟙 _ ≫
      lift (Prestack.dgPoints.algebra (Prestack.point ℚ)) (SSet.const (NFin.pt.{1} 1)) := by
    rw [moduleFamilyProj, Category.assoc, comp_lift, h₁, h₂, comp_lift, Category.comp_id,
      SSet.comp_const, Category.id_comp]
  refine ⟨hP.lift _ (𝟙 _) hw, hP.lift_snd _ _ _, fun s hs => he ?_⟩
  have h := values_edge s ⟨((toAnimated ℚ).app _ e, e), rfl⟩
  rw [hs, hP.lift_fst] at h
  exact h

/-- The modules of a pullback are those of the sheaf at the images of the points. -/
theorem values_underlyingPullback (f : X ⟶ Y) :
    Prestack.values ((Prestack.underlyingPullback f).app _ s) ≫
        Prestack.modulesOverPoints.module X =
      Prestack.dgPointsMap f ≫ Prestack.values s ≫ Prestack.modulesOverPoints.module Y := by
  rw [values_module, values_module]
  rfl

omit s in
/-- The values of the structure sheaf are the algebras of the points. -/
theorem values_structureSheaf (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (h : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex R) :
    (Prestack.modulesOverPoints.module Y).app _
        ((Prestack.values (Prestack.structureSheaf Y)).app _ y) = tupleVertex (unitTuple R) := by
  rw [values_evaluation]
  refine (Prestack.evaluation_structureSheaf Y y).trans ?_
  rw [h]
  exact unitSection_algebraVertex R

omit s in
/-- The values depend on the point and not only on its algebra: some sheaf on a doubled point has
two modules at the two points. -/
theorem exists_values_ne :
    ∃ (Y : Prestack ℚ) (s : (Prestack.QCoh Y : SSet.{1}) _⦋0⦌)
      (y y' : (Prestack.dgPoints Y : SSet.{1}) _⦋0⦌),
      (Prestack.dgPoints.algebra Y).app _ y = (Prestack.dgPoints.algebra Y).app _ y' ∧
        (Prestack.modulesOverPoints.module Y).app _ ((Prestack.values s).app _ y) ≠
          (Prestack.modulesOverPoints.module Y).app _ ((Prestack.values s).app _ y') := by
  obtain ⟨s, hs⟩ := Prestack.TwistedSheaf.exists_twistedSheaf_values
  refine ⟨_, s, (Prestack.dgPointsMap (Prestack.TwistedSheaf.atBit true)).app _
    (Prestack.groundPoint ℚ), (Prestack.dgPointsMap (Prestack.TwistedSheaf.atBit false)).app _
    (Prestack.groundPoint ℚ), rfl, fun h => hs ?_⟩
  rw [Prestack.coCartesianSectionsEval_pullback, Prestack.coCartesianSectionsEval_pullback,
    ← values_eval, ← values_eval]
  exact h

end Values

/-! ### The ground ring -/

section Edges

variable {C : Type*} [Category.{u} C] [SimplicialCategory C] {X Y : C}

/-- The edge of a map in the coherent nerve. -/
noncomputable def homEdge (f : X ⟶ Y) : (SimplicialNerve C) _⦋1⦌ :=
  (CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The edge of an identity is degenerate. -/
theorem homEdge_id (X : C) : homEdge (𝟙 X) = (SimplicialNerve C).σ 0
    ((CoherentNerve.ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X)) :=
  (congrArg ((CoherentNerve.ofNerve C).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq X).symm).trans
    (σ_naturality_apply (CoherentNerve.ofNerve C) (n := 0) 0 (ComposableArrows.mk₀ X))

/-- The ends of the edge of a map. -/
theorem homEdge_ends (f : X ⟶ Y) :
    (SimplicialNerve C).δ 1 (homEdge f) =
        (CoherentNerve.ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) ∧
      (SimplicialNerve C).δ 0 (homEdge f) =
        (CoherentNerve.ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ Y) :=
  ⟨(δ_naturality_apply (CoherentNerve.ofNerve C) (n := 0) 1 (ComposableArrows.mk₁ f)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    (δ_naturality_apply (CoherentNerve.ofNerve C) (n := 0) 0 (ComposableArrows.mk₁ f)).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- A map is determined by its edge. -/
theorem homEdge_injective : Function.Injective (homEdge : (X ⟶ Y) → _) := fun _ _ h =>
  eq_of_heq (congr_arg_heq (fun x : ComposableArrows C 1 => x.hom)
    (CoherentNerve.ofNerve_app_injective _ _ h))

end Edges

section Modules

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {M N : SemifreeModule R.1.obj}

/-- Every edge between two tuples of modules is that of a map. -/
theorem exists_homEdge {X Y : (moduleTuples k).Obj}
    (e : Edge (tupleVertex X : (moduleFamily k) _⦋0⦌) (tupleVertex Y)) :
    ∃ f : X ⟶ Y, homEdge f = e.edge := by
  obtain ⟨S, h₀, h₁⟩ := e
  obtain rfl : tupleOf ((moduleFamily k).δ 1 S) = X := congrArg tupleOf h₀
  obtain rfl : tupleOf ((moduleFamily k).δ 0 S) = Y := congrArg tupleOf h₁
  exact ⟨_, (CoherentNerve.eq_ofOrderFunctor_mk₁ (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 2))) (moduleTuples k).Obj from S)).symm⟩

/-- A module, as a tuple. -/
noncomputable abbrev single (M : SemifreeModule R.1.obj) : (moduleTuples k).Obj :=
  singleTuple R M

/-- The edge of a map of modules lies over the identity of the algebra exactly when the map does. -/
theorem homEdge_toAlgebra_eq_σ_iff (f : single M ⟶ single N) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (homEdge f) = (DGAlgebra k).σ 0 (algebraVertex R) ↔
      ∀ n, (f.1.app n).algHom = 𝟙 _ := by
  let F := CoherentNerve.underlying (moduleTuplesToAlgebras k)
  have hF (n) : (F.map f).1.app n = (f.1.app n).algHom := by
    rw [CoherentNerve.underlying_map]
    rfl
  have h : (moduleFamilyToAlgebra k).app (op ⦋1⦌) (homEdge f) = homEdge (F.map f) :=
    FurtherNotions.comp_edge _ f
  have h' : (DGAlgebra k).σ 0 (algebraVertex R) = homEdge (𝟙 (F.obj (single M))) :=
    (homEdge_id _).symm
  refine ⟨fun e n => (hF n).symm.trans (congrArg (fun g => g.1.app n)
    (homEdge_injective (h.symm.trans (e.trans h')))), fun e => h.trans (.trans (congrArg homEdge
      (Subtype.ext (NatTrans.ext (funext fun n => (hF n).trans (e n))))) h'.symm)⟩

/-- Likewise for the positions. -/
theorem homEdge_toNFin_eq_σ_iff (f : single M ⟶ single N) :
    (moduleFamilyToNFin k).app (op ⦋1⦌) (homEdge f) = NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) ↔
      ∀ n, (f.1.app n).indexHom = 𝟙 _ := by
  have h : (moduleFamilyToNFin k).app (op ⦋1⦌) (homEdge f) =
      ComposableArrows.mk₁ f ⋙ moduleTuplesToFinPtd k :=
    CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _
  have h' := nerve.σ₀_mk₀_eq (InfinityCat.FinPtd.of.{u + 1} 1)
  have hn (n) : (f.1.app n).indexHom = (f.1.app (op ⦋0⦌)).indexHom := by
    have := congrArg ModuleTuple.Hom.indexHom (f.1.naturality (n.unop.const ⦋0⦌ 0).op)
    exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))
  refine ⟨fun e n => (hn n).trans ?_, fun e => h.trans (.trans ?_ h'.symm)⟩
  · exact eq_of_heq (congr_arg_heq (fun x : ComposableArrows InfinityCat.FinPtd.{u + 1} 1 => x.hom)
      (h.symm.trans (e.trans h')))
  · exact ComposableArrows.ext₁ rfl rfl
      ((e _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A cycle of degree zero, with the constant forms on the point as coefficients. -/
noncomputable def constCycle (z : M.toDGModule.cycles 0) : (moduleCycles M) _⦋0⦌ :=
  ⟨DGModule.toLevel M (op ⦋0⦌) z.1, DGModule.toLevel_mem z.2.1, (DGModule.toLevel_d z.1).symm.trans
    ((congrArg (DGModule.toLevel M (op ⦋0⦌)) z.2.2).trans (map_zero _))⟩

/-- All forms on the point are constant. -/
theorem constCycle_bijective : Function.Bijective (constCycle : M.toDGModule.cycles 0 → _) := by
  refine ⟨fun z w h => Subtype.ext (DGModule.toLevel_bijective_zero.1 (congrArg Subtype.val h)),
    fun c => ?_⟩
  obtain ⟨z, hz⟩ := DGModule.toLevel_bijective_zero.2 c.1
  refine ⟨⟨z, DGModule.mem_deg_of_toLevel_mem (hz ▸ c.2.1), DGModule.toLevel_bijective_zero.1 ?_⟩,
    Subtype.ext hz⟩
  exact (DGModule.toLevel_d z).trans ((congrArg _ hz).trans (c.2.2.trans (map_zero _).symm))

/-- The map from the algebra to a module over it that sends `1` to the cycle `z`. -/
noncomputable def cycleHom (z : M.toDGModule.cycles 0) :
    single (SemifreeModule.unit R.1.obj) ⟶ single M :=
  ⟨{ app n := UnitMaps.ofCycle ((moduleCycles M).map (n.unop.const ⦋0⦌ 0).op (constCycle z))
     naturality n _ f := UnitMaps.ofCycle_naturality (constCycle z) (n.unop.const ⦋0⦌ 0).op f },
    fun _ _ => Category.comp_id _⟩

/-- Every map over the identity of the algebra is that of exactly one cycle. -/
theorem existsUnique_cycleHom (f : single (SemifreeModule.unit R.1.obj) ⟶ single M)
    (h : ∀ n, (f.1.app n).algHom = 𝟙 _ ∧ (f.1.app n).indexHom = 𝟙 _) :
    ∃! z, cycleHom z = f := by
  have hb := (bijective_moduleCyclesToUnitMaps M (op ⦋0⦌)).comp constCycle_bijective
  let F : (unitMaps M).obj (op ⦋0⦌) := ⟨⟨fun n _ => f.1.app n, fun g _ => f.1.naturality g⟩,
    fun n _ => h n⟩
  obtain ⟨z, hz⟩ := hb.2 F
  refine ⟨z, Subtype.ext (NatTrans.ext (funext fun n => congrArg (fun G =>
    G.1.app n (n.unop.const ⦋0⦌ 0).op) hz)), fun w hw => hb.1 (.trans (Subtype.ext
      (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))) hz.symm)⟩
  obtain rfl : θ = (n.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact congrArg (fun g => g.1.app n) hw

end Modules

section Ground

variable {k : Type u} [CommRing k]

/-- So the coercion of maps to them forgets nothing. -/
theorem isIso_coe : IsIso (CoeTail.coe (𝟙 (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1})) :
    (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) ⟶ DGAlgebra k) :=
  show IsIso (𝟙 _ ≫ Prestack.dgPoints.algebra (Prestack.point k)) from
    (Category.id_comp (Prestack.dgPoints.algebra (Prestack.point k))).symm ▸ isIso_algebra

/-- In particular this holds over `ℚ`. -/
theorem isIso_coe_rat : IsIso (CoeTail.coe (𝟙 (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1})) :
    (Prestack.dgPoints (Prestack.point ℚ) : SSet.{1}) ⟶ DGAlgebra ℚ) :=
  isIso_coe

/-- The values of a sheaf on the point are modules over the algebras as which its dg points are
read. -/
theorem values_toAlgebra [Algebra ℚ k]
    (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) :
    Prestack.values s ≫ Prestack.modulesOverPoints.module _ ≫ moduleFamilyToAlgebra k =
      CoeTail.coe (𝟙 (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1})) := by
  obtain ⟨t, ⟨h, h'⟩, -⟩ := existsUnique_values_point s
  have h₁ := h' =≫ fst _ _
  rw [moduleFamilyProj, Category.assoc, lift_fst, lift_fst] at h₁
  rw [← Category.assoc, ← h, Category.assoc, h₁]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The object `1` over the dg points of the point is the ring `k` as a module over itself. -/
theorem one_module : (Prestack.modulesOverPoints.module (Prestack.point k)).app _ 1 =
    tupleVertex (unitTuple (groundSemifree k)) :=
  rfl

/-- Over `ℚ` it is the module `ℚ`. -/
theorem one_module_rat : (Prestack.modulesOverPoints.module (Prestack.point ℚ)).app _ 1 =
    tupleVertex (unitTuple (groundSemifree ℚ)) :=
  one_module

/-- It is a value of the structure sheaf. -/
theorem exists_values_structureSheaf_eq_one [Algebra ℚ k] :
    ∃ y, (Prestack.values (Prestack.structureSheaf (Prestack.point k))).app (op ⦋0⦌) y = 1 := by
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    (Prestack.modulesOverPoints.proj (Prestack.point k)).app _ 1
  refine ⟨y, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (values_proj
      (Prestack.structureSheaf (Prestack.point k))) (op ⦋0⦌)) y
  · exact values_structureSheaf y (groundSemifree k) rfl

/-- A module over `k`, as an object over the dg points of the point. -/
noncomputable def ofModule (M : SemifreeModule (groundSemifree k).1.obj) :
    (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((1 : (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌).1.1,
      tupleVertex (singleTuple (groundSemifree k) M)),
    ((vertex_mem_fibre_iff _ _ _).1 (tupleVertex_mem (singleTuple _ M) rfl).1).symm,
    (vertex_mem_fibre_iff _ _ _).2 ((vertex_mem_fibre_iff (modProj _) _ _).1
      (tupleVertex_mem (singleTuple _ M) rfl).2)⟩

/-- The ring `k` as a module is the object `1`. -/
theorem ofModule_unit : ofModule (SemifreeModule.unit (groundSemifree k).1.obj) = 1 :=
  rfl

variable {M : SemifreeModule (groundSemifree k).1.obj}

/-- An edge out of `1` lies over the identity of `k`. -/
def IsOverIdentity (e : (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋1⦌) :
    Prop :=
  (Prestack.modulesOverPoints.proj _).app _ e = (Prestack.dgPoints (Prestack.point k) :
    SSet.{u + 1}).σ 0 ((Prestack.modulesOverPoints.proj _).app _ 1)

/-- The map from `k` to `M` that sends `1` to the cycle `z`. -/
noncomputable def cycleEdge (z : M.toDGModule.cycles 0) :
    Edge (1 : (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌) (ofModule M) :=
  let o : (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ := 1
  .mk ⟨((Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}).σ 0 o.1.1, homEdge (cycleHom z)),
      (σ_naturality_apply (Prestack.dgPoints.algebra (Prestack.point k)) 0 o.1.1).trans
        ((homEdge_toAlgebra_eq_σ_iff (cycleHom z)).2 fun _ => rfl).symm,
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
        ((homEdge_toNFin_eq_σ_iff (cycleHom z)).2 fun _ => rfl).symm⟩⟩
    (Subtype.ext (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) o.1.1)
      (homEdge_ends (cycleHom z)).1))
    (Subtype.ext (Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) o.1.1)
      (homEdge_ends (cycleHom z)).2))

/-- Every map over the identity of `k` is that of exactly one cycle. -/
theorem existsUnique_cycleEdge
    (e : Edge (1 : (Prestack.modulesOverPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (ofModule M)) (he : IsOverIdentity e.edge) : ∃! z, cycleEdge z = e := by
  obtain ⟨f, hf⟩ := exists_homEdge (X := single (SemifreeModule.unit (groundSemifree k).1.obj))
    (Y := single M) (e.map (Prestack.modulesOverPoints.module _))
  have hf' : homEdge f = e.edge.1.2 := hf
  have h₁ : (moduleFamilyToAlgebra k).app (op ⦋1⦌) (homEdge f) =
      (DGAlgebra k).σ 0 (algebraVertex (groundSemifree k)) := by
    refine (congrArg _ hf').trans (e.edge.2.1.symm.trans
      ((congrArg ((Prestack.dgPoints.algebra (Prestack.point k)).app (op ⦋1⦌)) he).trans ?_))
    exact σ_naturality_apply (Prestack.dgPoints.algebra (Prestack.point k)) 0 _
  have h₂ : (moduleFamilyToNFin k).app (op ⦋1⦌) (homEdge f) =
      NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.edge.2.2
    refine (congrArg _ hf').trans (hg.symm.trans ?_)
    exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => NFin.{u + 1}.map g.op (NFin.pt 1))
      (Subsingleton.elim _ _)
  obtain ⟨z, hz, hu⟩ := existsUnique_cycleHom f fun n =>
    ⟨(homEdge_toAlgebra_eq_σ_iff f).1 h₁ n, (homEdge_toNFin_eq_σ_iff f).1 h₂ n⟩
  refine ⟨z, Edge.ext (Subtype.ext (Prod.ext he.symm ((congrArg homEdge hz).trans hf'))),
    fun w hw => hu w (homEdge_injective ?_)⟩
  exact (congrArg (fun e => e.edge.1.2) hw).trans hf'.symm

variable (M) in
/-- The maps from `k` to a module `M` over `k`, over the identity of `k`, are the cycles of degree
zero of `M`: the images of `1`. -/
theorem exists_equiv_cycles :
    ∃ φ : {x : (mapsFromGround (SSet.const (ofModule M) : Δ[0] ⟶ _)).left _⦋0⦌ //
        IsOverIdentity (edge _ x)} ≃ M.toDGModule.cycles 0,
      ∀ x, (cycleEdge (φ x)).edge = edge _ x.1 := by
  obtain ⟨φ, hφ⟩ := exists_equiv_edge (ofModule M)
  let ψ : M.toDGModule.cycles 0 ≃ {e : Edge 1 (ofModule M) // IsOverIdentity e.edge} :=
    .ofBijective (fun z => ⟨cycleEdge z, rfl⟩) ((Function.bijective_iff_existsUnique _).2
      fun e => by simpa only [Subtype.ext_iff] using existsUnique_cycleEdge e.1 e.2)
  exact ⟨(φ.subtypeEquiv fun x => by rw [hφ]).trans ψ.symm, fun x => (congrArg (fun e => e.1.edge)
    (ψ.apply_symm_apply ⟨φ x.1, (congrArg _ (hφ x.1)).trans x.2⟩)).trans (hφ x.1)⟩

/-- For `M = k` these are the elements of `k`. -/
theorem nonempty_equiv_ground :
    Nonempty ({x : (mapsFromGround (SSet.const 1 : Δ[0] ⟶ (Prestack.modulesOverPoints
      (Prestack.point k) : SSet.{u + 1}))).left _⦋0⦌ // IsOverIdentity (edge _ x)} ≃ k) := by
  obtain ⟨φ, -⟩ := exists_equiv_cycles (SemifreeModule.unit (groundSemifree k).1.obj)
  refine ⟨φ.trans ⟨fun z => (show PUnit.{u + 1} →₀ k from z.1) PUnit.unit,
    fun r => ⟨(Finsupp.single PUnit.unit r : PUnit.{u + 1} →₀ k), fun _ => ?_, ?_⟩, fun z => ?_,
    fun r => ?_⟩⟩
  · show _ ∈ groundDeg k (0 - 0)
    simp [groundDeg]
  · refine (SemifreeModule.extendD_single (A := (groundAlgebra k).obj) _ PUnit.unit r).trans ?_
    exact (congrArg₂ (· + ·) (Finsupp.single_zero _) (smul_zero _)).trans (add_zero _)
  · exact Subtype.ext (Finsupp.ext fun _ => Finsupp.single_eq_same)
  · exact Finsupp.single_eq_same

end Ground

end DerivedGeometry.SheafValuesSanity
