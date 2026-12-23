/-
The open unions of smooth discs of a surface as representatives of the disks over it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Representatives
import Canon.Other.Proofs.FactorizationHomology.DiscOpens

/-!
# Open unions of smooth discs

Every embedding of a disjoint union of planes in a surface `M` is isomorphic over `M` to the
inclusion of its image.  The images are the open subsets that are disjoint unions of planes as
surfaces; in a small copy of `M` they form a small partially ordered set of unions of discs.

## Main results

* `FactorizationHomology.Bridge.isDiskUnion_restrict_imageOpens`: the image of a disjoint union
  of planes is one.
* `FactorizationHomology.Bridge.smoothDiscsRepresentatives`: the open unions of smooth discs are
  representatives of all the disjoint unions of planes over `M`.
-/

universe u w

open CategoryTheory Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

variable {M : Surface.{u} false}

/-- The image of a morphism of surfaces, an open subset. -/
def imageOpens {D : Surface.{u} false} (f : D ⟶ M) : Opens M :=
  ⟨range (Hom.toContinuousMap f), (Hom.isOpenEmbedding f).isOpen_range⟩

theorem coe_imageOpens {D : Surface.{u} false} (f : D ⟶ M) :
    (imageOpens f : Set M) = range (Hom.toContinuousMap f) :=
  rfl

theorem range_ofRestrict (U : Opens M) :
    range (Hom.toContinuousMap (M.ofRestrict U)) = (U : Set M) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem mono_hom {D N : Surface.{u} false} (f : D ⟶ N) : Mono f :=
  ⟨fun _ _ h => Subtype.ext (ContinuousMap.ext fun x =>
    Hom.injective f (congrArg (fun g => Hom.toContinuousMap g x) h))⟩

/-- A morphism is isomorphic over its target to the inclusion of its image. -/
theorem exists_iso_imageOpens {D : Surface.{u} false} (f : D ⟶ M) :
    ∃ e : D ≅ M.restrict (imageOpens f), e.hom ≫ M.ofRestrict (imageOpens f) = f := by
  obtain ⟨a, ha⟩ := Surface.exists_comp_eq_of_range_subset (M.ofRestrict (imageOpens f)) f
    (range_ofRestrict (imageOpens f)).symm.subset
  obtain ⟨b, hb⟩ := Surface.exists_comp_eq_of_range_subset f (M.ofRestrict (imageOpens f))
    (range_ofRestrict (imageOpens f)).subset
  have := mono_hom f
  have := mono_hom (M.ofRestrict (imageOpens f))
  exact ⟨⟨a, b, by rw [← cancel_mono f, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono (M.ofRestrict (imageOpens f)), Category.assoc, ha, hb,
      Category.id_comp]⟩, ha⟩

theorem isDiskUnion_of_iso {D D' : Surface.{u} false} (h : D.IsDiskUnion false) (e : D ≅ D') :
    D'.IsDiskUnion false := by
  obtain ⟨k, σ, φ, hσ, -, hdisj, hcover⟩ := h
  have hrange : ∀ a, range (Hom.toContinuousMap (φ a ≫ e.hom)) =
      Hom.toContinuousMap e.hom '' range (Hom.toContinuousMap (φ a)) := fun a => by
    rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
  refine ⟨k, σ, fun a => φ a ≫ e.hom, hσ, fun _ => trivial, fun a b hab => ?_, ?_⟩
  · change Disjoint (range _) (range _)
    rw [hrange, hrange, disjoint_image_iff (Hom.injective e.hom)]
    exact hdisj hab
  · simp_rw [hrange, ← image_iUnion, hcover]
    refine eq_univ_of_forall fun y => ⟨Hom.toContinuousMap e.inv y, trivial, ?_⟩
    exact congrArg (fun g => Hom.toContinuousMap g y) e.inv_hom_id

theorem isDiskUnion_restrict_imageOpens {D : Surface.{u} false} (hD : D.IsDiskUnion false)
    (f : D ⟶ M) : (M.restrict (imageOpens f)).IsDiskUnion false :=
  isDiskUnion_of_iso hD (exists_iso_imageOpens f).choose

/-- A disjoint union of planes is homeomorphic to finitely many copies of `ℝ²`. -/
theorem DiskCover.nonempty_homeomorph {D : Surface.{u} false} (c : DiskCover D) :
    Nonempty (Fin c.card × EuclideanSpace ℝ (Fin 2) ≃ₜ D) := by
  let g : Fin c.card × EuclideanSpace ℝ (Fin 2) → D := fun p =>
    Hom.toContinuousMap (c.emb p.1) (ModelDisk.ofPlane p.2)
  have hc : Continuous g := continuous_prod_of_discrete_left.2 fun a =>
    (Hom.toContinuousMap (c.emb a)).continuous.comp ModelDisk.continuous_ofPlane
  have hb : Function.Bijective g := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨h₁, h₂⟩ := c.eq_of_eq h
      exact Prod.ext h₁ (congrArg ModelDisk.toPlane h₂)
    · obtain ⟨a, p, hp⟩ := c.exists_eq x
      exact ⟨(a, ModelDisk.toPlane p), (congrArg _ (ModelDisk.ofPlane_toPlane p)).trans hp⟩
  refine ⟨(Equiv.ofBijective g hb).toHomeomorphOfContinuousOpen hc fun s hs => ?_⟩
  have h : g '' s = ⋃ a, Hom.toContinuousMap (c.emb a) ''
      (ModelDisk.toPlane ⁻¹' (Prod.mk a ⁻¹' s)) := by
    ext x
    simp only [mem_image, mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨a, y, hy, rfl⟩
      exact ⟨a, ModelDisk.ofPlane y, hy, rfl⟩
    · rintro ⟨a, p, hp, rfl⟩
      exact ⟨a, ModelDisk.toPlane p, hp, congrArg _ (ModelDisk.ofPlane_toPlane p)⟩
  change IsOpen (g '' s)
  rw [h]
  exact isOpen_iUnion fun a => (Hom.isOpenEmbedding _).isOpenMap _
    ((hs.preimage (Continuous.prodMk_right a)).preimage ModelDisk.continuous_toPlane)

section SmallCopy

variable {M₀ : Type w} [TopologicalSpace M₀] (e : M ≃ₜ M₀)

/-- The open subset of a surface under one of its copy. -/
def pullOpens (U : Opens M₀) : Opens M :=
  ⟨e ⁻¹' U, U.2.preimage e.continuous⟩

/-- The unions of discs in a copy of a surface that are smooth disjoint unions of planes. -/
abbrev SmoothDiscs : Type w :=
  {U : Canon.DiscOpens 2 M₀ // (M.restrict (pullOpens e U.1)).IsDiskUnion false}

/-- The image in the copy of a morphism from a disjoint union of planes. -/
def SmoothDiscs.ofHom {D : Surface.{u} false} (hD : D.IsDiskUnion false) (f : D ⟶ M) :
    SmoothDiscs e :=
  ⟨⟨⟨e '' range (Hom.toContinuousMap f),
      e.isOpenMap _ (Hom.isOpenEmbedding f).isOpen_range⟩, by
      obtain ⟨c⟩ := nonempty_diskCover hD
      obtain ⟨φ⟩ := c.nonempty_homeomorph
      let ι := e ∘ Hom.toContinuousMap f
      have hι : Topology.IsEmbedding ι :=
        e.isEmbedding.comp (Hom.isOpenEmbedding f).isEmbedding
      exact ⟨c.card, ⟨((Homeomorph.setCongr (range_comp e (Hom.toContinuousMap f))).symm.trans
        hι.toHomeomorph.symm).trans φ.symm⟩⟩⟩, by
    have h : pullOpens e ⟨e '' range (Hom.toContinuousMap f),
        e.isOpenMap _ (Hom.isOpenEmbedding f).isOpen_range⟩ = imageOpens f :=
      Opens.ext (e.injective.preimage_image _)
    rw [h]
    exact isDiskUnion_restrict_imageOpens hD f⟩

theorem SmoothDiscs.pullOpens_ofHom {D : Surface.{u} false} (hD : D.IsDiskUnion false)
    (f : D ⟶ M) : pullOpens e (SmoothDiscs.ofHom e hD f).1.1 = imageOpens f :=
  Opens.ext (e.injective.preimage_image _)

/-- The inclusion of a union of smooth discs, at a disjoint union of planes, is isomorphic to it
over the surface. -/
theorem SmoothDiscs.exists_iso_ofHom {D : Surface.{u} false} (hD : D.IsDiskUnion false)
    (f : D ⟶ M) : ∃ i : D ≅ M.restrict (pullOpens e (SmoothDiscs.ofHom e hD f).1.1),
      i.hom ≫ M.ofRestrict _ = f := by
  rw [SmoothDiscs.pullOpens_ofHom]
  exact exists_iso_imageOpens f

/-- The unions of smooth discs are representatives of the disjoint unions of planes over the
surface. -/
def smoothDiscsRepresentatives :
    DiskFunctor.Representatives (Surface.IsDiskUnion false) M (SmoothDiscs e) where
  obj U := ⟨M.restrict (pullOpens e U.1.1), U.2⟩
  incl _ := M.ofRestrict _
  mono _ := mono_hom _
  rep D f := SmoothDiscs.ofHom e D.2 f
  toRep D f := (SmoothDiscs.exists_iso_ofHom e D.2 f).choose.hom
  toRep_incl D f := (SmoothDiscs.exists_iso_ofHom e D.2 f).choose_spec
  exists_repHom {D D'} _ f' f w := DiskFunctor.Representatives.exists_hom_of_iso _
    (SmoothDiscs.exists_iso_ofHom e D.2 f).choose_spec
    (SmoothDiscs.exists_iso_ofHom e D'.2 f').choose_spec w

theorem SmoothDiscs.le_iff {U V : SmoothDiscs e} :
    U ≤ V ↔ pullOpens e U.1.1 ≤ pullOpens e V.1.1 :=
  (e.surjective.preimage_subset_preimage_iff).symm

/-- An inclusion of unions of smooth discs as a morphism over the surface. -/
def SmoothDiscs.hom {U V : SmoothDiscs e} (h : U ≤ V) :
    ((smoothDiscsRepresentatives e).obj U).1 ⟶ ((smoothDiscsRepresentatives e).obj V).1 :=
  M.homOfLE ((SmoothDiscs.le_iff e).1 h)

theorem SmoothDiscs.hom_incl {U V : SmoothDiscs e} (h : U ≤ V) :
    SmoothDiscs.hom e h ≫ (smoothDiscsRepresentatives e).incl V =
      (smoothDiscsRepresentatives e).incl U :=
  Surface.homOfLE_ofRestrict M _

theorem SmoothDiscs.le_of_comp {U V : SmoothDiscs e}
    (a : ((smoothDiscsRepresentatives e).obj U).1 ⟶ ((smoothDiscsRepresentatives e).obj V).1)
    (h : a ≫ (smoothDiscsRepresentatives e).incl V = (smoothDiscsRepresentatives e).incl U) :
    U ≤ V := by
  refine (SmoothDiscs.le_iff e).2 fun x hx => ?_
  let x' : ((smoothDiscsRepresentatives e).obj U).1 := ⟨x, hx⟩
  have h' : (Hom.toContinuousMap a x').1 = x :=
    congrArg (fun g => Hom.toContinuousMap g x') h
  exact (congrArg (fun y => y ∈ pullOpens e V.1.1) h').mp (Hom.toContinuousMap a x').2

theorem SmoothDiscs.eq_hom {U V : SmoothDiscs e}
    (a : ((smoothDiscsRepresentatives e).obj U).1 ⟶ ((smoothDiscsRepresentatives e).obj V).1)
    (h : a ≫ (smoothDiscsRepresentatives e).incl V = (smoothDiscsRepresentatives e).incl U) :
    a = SmoothDiscs.hom e (SmoothDiscs.le_of_comp e a h) := by
  have := (smoothDiscsRepresentatives e).mono V
  rw [← cancel_mono ((smoothDiscsRepresentatives e).incl V), h, SmoothDiscs.hom_incl]

end SmallCopy

end FactorizationHomology.Bridge

end
