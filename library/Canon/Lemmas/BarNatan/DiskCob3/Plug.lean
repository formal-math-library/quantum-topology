/-
Smoothings and cobordisms placed into a part of the disc along a homeomorphism.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth

/-!
# Plugging smoothings and cobordisms

A homeomorphism of the plane that takes the disc to a part of the disc plugs smoothings and
cobordisms into this part; off it the smoothing stays as it is, and the cobordism is vertical.

## Main definitions

* `BarNatan.DiskCob3.Plugs g R S₀ S`: the smoothing `S` consists of the set `R` and of the image of
  the smoothing `S₀` under `g`.
* `BarNatan.DiskCob3.plug hS hT f`: the cobordism `f`, plugged into the disc by `g`.

## Main results

* `BarNatan.DiskCob3.plug_id`, `BarNatan.DiskCob3.plug_comp`: plugging is functorial.
* `BarNatan.DiskCob3.plug_birth`, `BarNatan.DiskCob3.plug_death`, `BarNatan.DiskCob3.plug_move`:
  births and deaths of circles and moved cobordisms are plugged to such.
* `BarNatan.DiskCob3.move_plug`: a homeomorphism of the whole disc carries plugged cobordisms to
  plugged cobordisms.
* `BarNatan.DiskCob3.plug_plug`: plugging twice.
-/

open Set Metric Topology CategoryTheory
open TopManifold (HasFlatChartAt)

noncomputable section

namespace BarNatan.DiskCob3

open EmbeddedCob3 (stack curtain mem_solidCylinder)

variable {B B₀ : Set ℂ} {g : ℂ ≃ₜ ℂ} {R : Set ℂ} {S₀ T₀ U₀ : DiskCob3 B₀} {S T U : DiskCob3 B}
  {C : Set (ℂ × ℝ)}

/-- The smoothing `S` is the smoothing `S₀`, plugged into the set `R`: the homeomorphism `g` takes
the disc to a part of the disc, off which the set `R` lies, and `S` consists of `R` and of the image
of `S₀`. -/
structure Plugs (g : ℂ ≃ₜ ℂ) (R : Set ℂ) (S₀ : DiskCob3 B₀) (S : DiskCob3 B) : Prop where
  image_subset : g '' closedBall 0 1 ⊆ ball 0 1
  disjoint : Disjoint R (g '' ball 0 1)
  curve_eq : S.curve = R ∪ g '' S₀.curve

/-- The surface `C`, plugged into the curtain over the set `R` by the homeomorphism `g`. -/
def plugSurface (g : ℂ ≃ₜ ℂ) (R : Set ℂ) (C : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  g.symm.prodCongr (Homeomorph.refl ℝ) ⁻¹' C ∪ R ×ˢ Icc 0 1

theorem mem_plugSurface {z : ℂ} {t : ℝ} :
    (z, t) ∈ plugSurface g R C ↔ (g.symm z, t) ∈ C ∨ z ∈ R ∧ t ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Near the wall a cobordism is the curtain over its top edge. -/
theorem IsCobordism.exists_ring (hC : IsCobordism S T C) : ∃ r < 1, ∀ z, r < ‖z‖ →
    ∀ t ∈ Icc (0 : ℝ) 1, ((z, t) ∈ C ↔ z ∈ S.curve) := by
  obtain ⟨r, hr, h⟩ := hC.exists_radial
  obtain ⟨r', hr', h'⟩ := DiskCob3.exists_radial S
  refine ⟨max r r', max_lt hr hr', fun z hz t ht => ?_⟩
  rw [max_lt_iff] at hz
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · rw [h z t hz.1 h1 ht.1 ht.2, h' z hz.2 h1]
  · exact iff_of_false (fun h2 => h1.not_ge (mem_solidCylinder.1 (hC.subset_solidCylinder h2)).1)
      fun h2 => h1.not_ge (mem_closedBall_zero_iff.1 (S.subset_closedBall h2))

namespace Plugs

theorem mem_iff (hS : Plugs g R S₀ S) {z : ℂ} : z ∈ S.curve ↔ g.symm z ∈ S₀.curve ∨ z ∈ R := by
  rw [hS.curve_eq, g.image_eq_preimage_symm, union_comm]
  rfl

/-- A smoothing that is plugged into a set is determined. -/
theorem unique (hS : Plugs g R S₀ S) (hT : Plugs g R S₀ T) : S = T := by
  have h := hS.curve_eq.trans hT.curve_eq.symm
  obtain ⟨X, _, _, _, _⟩ := S
  obtain ⟨Y, _, _, _, _⟩ := T
  obtain rfl : X = Y := h
  rfl

variable (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T)

include hS

theorem notMem {z : ℂ} (hz : z ∈ R) : 1 ≤ ‖g.symm z‖ := by
  by_contra! h
  exact disjoint_left.1 hS.disjoint hz ⟨g.symm z, mem_ball_zero_iff.2 h, g.apply_symm_apply z⟩

theorem norm_lt_one {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖g w‖ < 1 :=
  mem_ball_zero_iff.1 (hS.image_subset ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩)

include hT

/-- A cobordism plugged into a curtain is a cobordism. -/
theorem isCobordism (hC : IsCobordism S₀ T₀ C) : IsCobordism S T (plugSurface g R C) := by
  obtain ⟨r, hr, hring⟩ := hC.exists_ring
  have hlevel : ∀ {z t}, t ∈ Icc (0 : ℝ) 1 →
      ((z, t) ∈ plugSurface g R C ↔ (g.symm z, t) ∈ C ∨ z ∈ R) := fun ht =>
    or_congr_right (and_iff_left ht)
  refine .of_radial ?_ ?_ ?_ ?_ ?_ ?_
  · have : plugSurface g R C = g.symm.prodCongr (Homeomorph.refl ℝ) ⁻¹' C ∪
        (S.curve \ g '' ball 0 1) ×ˢ Icc 0 1 := by
      ext ⟨z, t⟩
      refine or_congr_right' fun h => and_congr_left fun ht => ?_
      have h' : (g.symm z, t) ∉ C := h
      rw [mem_sdiff, hS.mem_iff, g.image_eq_preimage_symm, mem_preimage, mem_ball_zero_iff, not_lt]
      refine ⟨fun hz => ⟨Or.inr hz, hS.notMem hz⟩, fun hz => hz.1.resolve_left fun h1 => h' ?_⟩
      exact (hring _ (hr.trans_le hz.2) t ht).2 h1
    rw [this]
    exact (hC.isCompact.isClosed.preimage (Homeomorph.continuous _)).union
      ((S.isCompact.isClosed.sdiff (g.isOpenMap _ isOpen_ball)).prod isClosed_Icc)
  · rintro ⟨z, t⟩ (h | h)
    · have h1 := mem_solidCylinder.1 (hC.subset_solidCylinder h)
      have h2 := hS.norm_lt_one h1.1
      exact mem_solidCylinder.2 ⟨(g.apply_symm_apply z ▸ h2).le, h1.2⟩
    · exact ⟨S.subset_closedBall (hS.mem_iff.2 (Or.inr h.1)), h.2⟩
  · obtain ⟨ε, hε, h⟩ := hC.exists_top
    refine ⟨min ε 1, lt_min hε one_pos, fun z t ht ht' => ?_⟩
    rw [hlevel ⟨by linarith [min_le_right ε 1], ht'⟩, hS.mem_iff,
      h _ t (by linarith [min_le_left ε 1]) ht']
  · obtain ⟨ε, hε, h⟩ := hC.exists_bottom
    refine ⟨min ε 1, lt_min hε one_pos, fun z t ht ht' => ?_⟩
    rw [hlevel ⟨ht, by linarith [min_le_right ε 1]⟩, hT.mem_iff,
      h _ t ht (by linarith [min_le_left ε 1])]
  · obtain ⟨s, hs, h⟩ := exists_radial S
    obtain ⟨s', hs', h'⟩ := exists_lt_subset_ball
      (g.isClosedMap _ (isClosed_closedBall (x := 0) (ε := 1))) hS.image_subset
    refine ⟨max s s', max_lt hs hs', fun z t hz hz' ht ht' => ?_⟩
    rw [max_lt_iff] at hz
    have h1 : ¬‖g.symm z‖ ≤ 1 := fun h1 => by
      have := h' ⟨g.symm z, mem_closedBall_zero_iff.2 h1, g.apply_symm_apply z⟩
      linarith [mem_ball_zero_iff.1 this]
    rw [hlevel ⟨ht, ht'⟩, ← h z hz.1 hz', hS.mem_iff]
    refine (or_iff_right fun h2 => h1 (mem_solidCylinder.1 (hC.subset_solidCylinder h2)).1).trans
      (or_iff_right fun h2 => h1 (mem_closedBall_zero_iff.1 (S₀.subset_closedBall h2))).symm
  · rintro ⟨z, t⟩ hp hp'
    obtain ⟨hz, ht⟩ := mem_openCylinder.1 hp'
    rw [hlevel (Ioo_subset_Icc_self ht)] at hp
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [g.symm_apply_apply] at hp
    rcases lt_or_ge ‖w‖ 1 with h1 | h1
    · have hR : ∀ v ∈ ball (0 : ℂ) 1, g v ∉ R := fun v hv hR =>
        disjoint_left.1 hS.disjoint hR (mem_image_of_mem g hv)
      have hw := mem_ball_zero_iff.2 h1
      refine ((hC.isFlat (w, t) (hp.resolve_right (hR w hw))
        (mem_openCylinder.2 ⟨h1, ht⟩)).image_homeomorph
        (g.prodCongr (Homeomorph.refl ℝ))).of_inter_eq (W := (g '' ball 0 1) ×ˢ Ioo 0 1)
        ((g.isOpenMap _ isOpen_ball).prod isOpen_Ioo) ⟨mem_image_of_mem g hw, ht⟩ ?_
      ext ⟨v, s⟩
      refine and_congr_left fun hv => ?_
      obtain ⟨⟨v, hv, rfl⟩, hs⟩ := hv
      rw [hlevel (Ioo_subset_Icc_self hs), or_iff_left (hR v hv), g.symm_apply_apply]
      exact (g.prodCongr (Homeomorph.refl ℝ)).injective.mem_set_image (a := (v, s))
    · have hring' : ∀ v, v ∉ closedBall 0 r → ∀ s ∈ Ioo (0 : ℝ) 1,
          ((g v, s) ∈ plugSurface g R C ↔ g v ∈ S.curve) := fun v hv s hs => by
        rw [mem_closedBall_zero_iff, not_le] at hv
        have hs' := Ioo_subset_Icc_self hs
        rw [hlevel hs', hS.mem_iff, g.symm_apply_apply, hring v hv s hs']
      have hw : w ∉ closedBall 0 r := fun h => by linarith [mem_closedBall_zero_iff.1 h]
      refine ((S.isFlat _ ((hring' w hw t ht).1 ?_) hz).prod_univ t).of_inter_eq
        (W := (g '' closedBall 0 r)ᶜ ×ˢ Ioo 0 1)
        ((g.isClosedMap _ isClosed_closedBall).isOpen_compl.prod isOpen_Ioo) ⟨?_, ht⟩ ?_
      · rwa [hlevel (Ioo_subset_Icc_self ht), g.symm_apply_apply]
      · rwa [mem_compl_iff, g.injective.mem_set_image]
      · ext ⟨v, s⟩
        refine and_congr_left fun hv => ?_
        obtain ⟨v, rfl⟩ := g.surjective v
        exact (and_iff_left trivial).trans
          (hring' v (fun h => hv.1 (mem_image_of_mem g h)) s hv.2).symm

omit hT in
/-- A smoothing can be exchanged for every other one in the place where it is plugged. -/
theorem exists_plugs (V₀ : DiskCob3 B₀) : ∃ V : DiskCob3 B, Plugs g R V₀ V := by
  obtain ⟨r, hr, hring⟩ : ∃ r < 1, ∀ w, r < ‖w‖ → (w ∈ V₀.curve ↔ w ∈ S₀.curve) := by
    obtain ⟨r, hr, h⟩ := exists_radial V₀
    obtain ⟨r', hr', h'⟩ := exists_radial S₀
    refine ⟨max r r', max_lt hr hr', fun w hw => ?_⟩
    rw [max_lt_iff] at hw
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · rw [h w hw.1 h1, h' w hw.2 h1]
    · exact iff_of_false (fun h2 => h1.not_ge (mem_closedBall_zero_iff.1 (V₀.subset_closedBall h2)))
        fun h2 => h1.not_ge (mem_closedBall_zero_iff.1 (S₀.subset_closedBall h2))
  have hout : ∀ w, r < ‖w‖ → (g w ∈ R ∪ g '' V₀.curve ↔ g w ∈ S.curve) := fun w hw => by
    rw [hS.curve_eq, mem_union, mem_union, g.injective.mem_set_image, g.injective.mem_set_image,
      hring w hw]
  refine ⟨⟨R ∪ g '' V₀.curve, isSmoothing_of_radial S.finite S.subset_sphere ?_ ?_ ?_
    fun z hz hz' => ?_⟩, hS.image_subset, hS.disjoint, rfl⟩
  · have : R ∪ g '' V₀.curve = g '' V₀.curve ∪ (S.curve \ g '' ball 0 1) := by
      ext z
      obtain ⟨w, rfl⟩ := g.surjective z
      rw [union_comm]
      refine or_congr_right' fun h => ?_
      rw [mem_sdiff, g.injective.mem_set_image, mem_ball_zero_iff, not_lt]
      refine ⟨fun hw => ⟨hS.mem_iff.2 (Or.inr hw), ?_⟩, fun hw => ?_⟩
      · simpa using hS.notMem hw
      · exact ((hout w (hr.trans_le hw.2)).2 hw.1).resolve_right h
    rw [this]
    exact (g.isClosedMap _ V₀.isCompact.isClosed).union
      (S.isCompact.isClosed.sdiff (g.isOpenMap _ isOpen_ball))
  · refine union_subset (fun z hz => S.subset_closedBall (hS.mem_iff.2 (Or.inr hz))) ?_
    exact ((image_mono V₀.subset_closedBall).trans hS.image_subset).trans ball_subset_closedBall
  · obtain ⟨s, hs, h⟩ := exists_radial S
    obtain ⟨s', hs', h'⟩ := exists_lt_subset_ball
      (g.isClosedMap _ (isClosed_closedBall (x := 0) (ε := 1))) hS.image_subset
    refine ⟨max s s', max_lt hs hs', fun z hz hz' => ?_⟩
    rw [max_lt_iff] at hz
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [hout w (hr.trans ?_), h _ hz.1 hz']
    by_contra! h1
    have := mem_ball_zero_iff.1 (h' (mem_image_of_mem g (mem_closedBall_zero_iff.2 h1)))
    linarith
  · obtain ⟨w, rfl⟩ := g.surjective z
    rcases lt_or_ge ‖w‖ 1 with h1 | h1
    · have hR : ∀ v ∈ ball (0 : ℂ) 1, g v ∉ R := fun v hv hR =>
        disjoint_left.1 hS.disjoint hR (mem_image_of_mem g hv)
      have hw := mem_ball_zero_iff.2 h1
      have hwV := g.injective.mem_set_image.1 (hz.resolve_left (hR w hw))
      refine ((V₀.isFlat w hwV h1).image_homeomorph g).of_inter_eq (g.isOpenMap _ isOpen_ball)
        (mem_image_of_mem g hw) ?_
      ext v
      refine and_congr_left fun hv => ?_
      obtain ⟨v, hv, rfl⟩ := hv
      exact (or_iff_right (hR v hv)).symm
    · refine (S.isFlat _ ((hout w (hr.trans_le h1)).1 hz) hz').of_inter_eq
        (g.isClosedMap _ (isClosed_closedBall (x := 0) (ε := r))).isOpen_compl ?_ ?_
      · rw [mem_compl_iff, g.injective.mem_set_image, mem_closedBall_zero_iff]
        linarith
      · ext v
        refine and_congr_left fun hv => ?_
        obtain ⟨v, rfl⟩ := g.surjective v
        refine (hout v ?_).symm
        rwa [mem_compl_iff, g.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at hv

omit hT in
theorem mem_openCylinder_of_plug {p : ℂ × ℝ}
    (hp : g.symm.prodCongr (Homeomorph.refl ℝ) p ∈ openCylinder) : p ∈ openCylinder := by
  obtain ⟨z, t⟩ := p
  obtain ⟨h, ht⟩ := mem_openCylinder.1 hp
  exact mem_openCylinder.2 ⟨g.apply_symm_apply z ▸ hS.norm_lt_one h.le, ht⟩

omit hT in
theorem plug_notMem_openCylinder {p : ℂ × ℝ} (hp : p ∈ R ×ˢ Icc (0 : ℝ) 1) :
    g.symm.prodCongr (Homeomorph.refl ℝ) p ∉ openCylinder := fun h =>
  (hS.notMem hp.1).not_gt (mem_openCylinder.1 h).1

end Plugs

/-- The cobordism `f`, plugged into the disc by the homeomorphism `g`. -/
def plug (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) : (S₀ ⟶ T₀) → (S ⟶ T) :=
  Quotient.map (fun C => ⟨plugSurface g R C.1, hS.isCobordism hT C.2⟩) fun _ _ h =>
    Isotopic.union (fun _ => hS.mem_openCylinder_of_plug) h fun _ => hS.plug_notMem_openCylinder

variable (hS : Plugs g R S₀ S) (hT : Plugs g R T₀ T) (hU : Plugs g R U₀ U)

theorem plug_homMk (hC : IsCobordism S₀ T₀ C) :
    plug hS hT (homMk C hC) = homMk (plugSurface g R C) (hS.isCobordism hT hC) :=
  rfl

@[simp]
theorem plug_id : plug hS hS (𝟙 S₀) = 𝟙 S := by
  have : plugSurface g R (curtain S₀.curve) = curtain S.curve := by
    ext ⟨z, t⟩
    rw [mem_plugSurface, EmbeddedCob3.mem_curtain, EmbeddedCob3.mem_curtain, hS.mem_iff, mem_Icc,
      or_and_right]
  simp only [id_eq_homMk, plug_homMk, this]

theorem plug_comp (f : S₀ ⟶ T₀) (f' : T₀ ⟶ U₀) :
    plug hS hU (f ≫ f') = plug hS hT f ≫ plug hT hU f' := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨D, hD, rfl⟩ := exists_eq_homMk f'
  have : plugSurface g R (stack C D) = stack (plugSurface g R C) (plugSurface g R D) := by
    ext ⟨z, t⟩
    rw [mem_plugSurface, EmbeddedCob3.mem_stack, EmbeddedCob3.mem_stack, mem_plugSurface,
      mem_plugSurface, or_or_or_comm, ← and_or_left]
    refine or_congr_right (and_congr_right' ⟨fun h => ?_, fun h => ?_⟩)
    · exact (le_total t (1 / 2)).imp (fun h' => ⟨by linarith [h.1], by linarith⟩)
        fun h' => ⟨by linarith, by linarith [h.2]⟩
    · rcases h with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  simp only [homMk_comp_homMk, plug_homMk, this]

/-! ### Births and deaths of circles -/

theorem plugSurface_eq (g : ℂ ≃ₜ ℂ) (R : Set ℂ) (C : Set (ℂ × ℝ)) :
    plugSurface g R C = g.prodCongr (Homeomorph.refl ℝ) '' C ∪ R ×ˢ Icc 0 1 := by
  rw [(g.prodCongr (Homeomorph.refl ℝ)).image_eq_preimage_symm]
  rfl

variable {E : Set ℂ}

include hS hT in
/-- A circle that is added to the plugged smoothing is added to the whole smoothing. -/
theorem AddsDisc.plug (h : AddsDisc S₀ T₀ E) : AddsDisc S T (g '' E) where
  isDisc := by
    obtain ⟨f, rfl⟩ := h.isDisc
    exact ⟨f.trans g, image_comp g f _⟩
  subset := (image_mono (h.subset.trans ball_subset_closedBall)).trans hS.image_subset
  disjoint := by
    rw [hS.curve_eq]
    exact (hS.disjoint.mono_right (image_mono h.subset)).union_left
      ((disjoint_image_iff g.injective).2 h.disjoint)
  curve_eq := by
    rw [hT.curve_eq, hS.curve_eq, h.curve_eq, image_union, g.image_frontier, union_assoc]

theorem plug_birth (h : AddsDisc S₀ T₀ E) : plug hS hT h.birth = (h.plug hS hT).birth := by
  have : plugSurface g R (birthSurface S₀.curve E) = birthSurface S.curve (g '' E) := by
    rw [plugSurface_eq, image_birthSurface, hS.curve_eq, birthSurface, birthSurface, curtain,
      curtain, union_prod, union_comm, union_assoc]
  simp only [AddsDisc.birth, plug_homMk, this]

theorem plug_death (h : AddsDisc S₀ T₀ E) : plug hT hS h.death = (h.plug hS hT).death := by
  have : plugSurface g R (deathSurface S₀.curve E) = deathSurface S.curve (g '' E) := by
    rw [plugSurface_eq, image_deathSurface, hS.curve_eq, deathSurface, deathSurface, curtain,
      curtain, union_prod, union_comm, union_assoc]
  simp only [AddsDisc.death, plug_homMk, this]

/-! ### Homeomorphisms of the plugged disc -/

section Conjugate

variable {m m' : ℂ ≃ₜ ℂ} {M : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)} {S₀' T₀' : DiskCob3 B₀} {S' T' : DiskCob3 B}

include hS in
theorem Plugs.exists_lt {r : ℝ} (hr : r < 1) : ∃ s < 1, ∀ z, s < ‖z‖ → r < ‖g.symm z‖ := by
  obtain ⟨s, hs, h⟩ := exists_lt_subset_ball
    (g.isClosedMap _ (isClosed_closedBall (x := 0) (ε := r)))
    ((image_mono (closedBall_subset_closedBall hr.le)).trans hS.image_subset)
  refine ⟨s, hs, fun z hz => ?_⟩
  by_contra! h1
  have := mem_ball_zero_iff.1 (h ⟨g.symm z, mem_closedBall_zero_iff.2 h1, g.apply_symm_apply z⟩)
  linarith

/-- The homeomorphism `m` of the disc, carried out in the place to which `g` takes the disc. -/
def conj (g m : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := (g.symm.trans m).trans g

theorem conj_apply (g m : ℂ ≃ₜ ℂ) (z : ℂ) : conj g m z = g (m (g.symm z)) := rfl

/-- The homeomorphism `M` of the cylinder, carried out in the place to which `g` takes it. -/
def conjTrack (g : ℂ ≃ₜ ℂ) (M : (ℂ × ℝ) ≃ₜ (ℂ × ℝ)) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  ((g.prodCongr (Homeomorph.refl ℝ)).symm.trans M).trans (g.prodCongr (Homeomorph.refl ℝ))

include hS in
theorem IsTrack.conj (hM : IsTrack m m' M) :
    IsTrack (DiskCob3.conj g m) (DiskCob3.conj g m') (conjTrack g M) := by
  obtain ⟨⟨ε, hε, h1⟩, ⟨ε', hε', h2⟩, r, hr, h3⟩ := hM
  obtain ⟨s, hs, h⟩ := hS.exists_lt hr
  have key : ∀ z t, conjTrack g M (z, t) = g.prodCongr (Homeomorph.refl ℝ) (M (g.symm z, t)) :=
    fun _ _ => rfl
  refine ⟨⟨ε, hε, fun z t ht => ?_⟩, ⟨ε', hε', fun z t ht => ?_⟩, s, hs, fun z t hz => ?_⟩
  · rw [key, h1 _ t ht]
    rfl
  · rw [key, h2 _ t ht]
    rfl
  · rw [key, h3 _ t (h z hz)]
    exact Prod.ext (g.apply_symm_apply z) rfl

/-- A homeomorphism of the disc that carries one smoothing to another one carries the plugged
smoothings to each other. -/
theorem Carries.plug (hm : Carries m S₀ S₀') (hS : Plugs g R S₀ S) (hS' : Plugs g R S₀' S') :
    Carries (conj g m) S S' := by
  refine ⟨(hm.isInner.isTrack_prod.conj hS).isInner_left, ?_⟩
  have h1 : conj g m '' R = R := by
    obtain ⟨r, hr, h⟩ := hm.isInner
    refine (image_congr fun z hz => ?_).trans (image_id R)
    rw [conj_apply, h _ (hr.trans_le (hS.notMem hz)), g.apply_symm_apply, id]
  have h2 : conj g m '' (g '' S₀.curve) = g '' S₀'.curve := by
    rw [← hm.image_eq, image_image, image_image]
    exact image_congr fun z _ => by rw [conj_apply, g.symm_apply_apply]
  rw [hS.curve_eq, hS'.curve_eq, image_union, h1, h2]

/-- A moved cobordism is plugged to a moved cobordism. -/
theorem plug_move (hm : Carries m S₀ S₀') (hm' : Carries m' T₀ T₀') (hS' : Plugs g R S₀' S')
    (hT' : Plugs g R T₀' T') (f : S₀ ⟶ T₀) :
    plug hS' hT' (move hm hm' f) = move (hm.plug hS hS') (hm'.plug hT hT') (plug hS hT f) := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  obtain ⟨M, hM⟩ := exists_isTrack hm.isInner hm'.isInner
  rw [hM.move_homMk, plug_homMk, plug_homMk, (hM.conj hS).move_homMk]
  have h1 : conjTrack g M '' R ×ˢ Icc 0 1 = R ×ˢ Icc 0 1 := by
    obtain ⟨r, hr, h⟩ := hM.wall
    refine (image_congr fun p hp => ?_).trans (image_id _)
    change g.prodCongr (Homeomorph.refl ℝ) (M (g.symm p.1, p.2)) = p
    rw [h _ _ (hr.trans_le (hS.notMem hp.1))]
    exact Prod.ext (g.apply_symm_apply _) rfl
  have h2 : plugSurface g R (M '' C) = conjTrack g M '' plugSurface g R C := by
    rw [plugSurface_eq, plugSurface_eq, image_union, h1, image_image, image_image]
    congr 1
    refine image_congr fun p _ => congrArg (fun q => g.prodCongr (Homeomorph.refl ℝ) (M q)) ?_
    exact ((g.prodCongr (Homeomorph.refl ℝ)).symm_apply_apply p).symm
  simp only [h2]

/-- The isomorphism that a homeomorphism of the disc gives is plugged to such an isomorphism. -/
theorem plug_traceIso_hom (hm : Carries m S₀ S₀') (hS' : Plugs g R S₀' S') :
    plug hS hS' (traceIso hm).hom = (traceIso (hm.plug hS hS')).hom := by
  rw [traceIso_hom, plug_move hS hS (Carries.refl S₀) hm hS hS', plug_id, traceIso_hom]
  have key : ∀ {k : ℂ ≃ₜ ℂ} (_ : k = Homeomorph.refl ℂ) (c : Carries k S S),
      move c (hm.plug hS hS') (𝟙 S) = move (Carries.refl S) (hm.plug hS hS') (𝟙 S) := by
    rintro _ rfl _
    rfl
  exact key (Homeomorph.ext g.apply_symm_apply) _

end Conjugate

section Image

variable {k : ℂ ≃ₜ ℂ} {S' T' : DiskCob3 B}

theorem image_trans (g k : ℂ ≃ₜ ℂ) (A : Set ℂ) : g.trans k '' A = k '' (g '' A) :=
  image_comp k g A

include hS in
/-- A homeomorphism of the disc carries a plugged smoothing to a plugged smoothing. -/
theorem Plugs.image (hk : Carries k S S') : Plugs (g.trans k) (k '' R) S₀ S' where
  image_subset := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_ball_zero_iff.2 (hk.isInner.norm_lt_one
      (hS.norm_lt_one (mem_closedBall_zero_iff.1 hw)))
  disjoint := by
    rw [image_trans]
    exact (disjoint_image_iff k.injective).2 hS.disjoint
  curve_eq := by rw [← hk.image_eq, hS.curve_eq, image_union, image_trans]

/-- A homeomorphism of the disc carries a plugged cobordism to a plugged cobordism. -/
theorem move_plug (hk : Carries k S S') (hk' : Carries k T T') (f : S₀ ⟶ T₀) :
    move hk hk' (plug hS hT f) = plug (hS.image hk) (hT.image hk') f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have : k.prodCongr (Homeomorph.refl ℝ) '' plugSurface g R C =
      plugSurface (g.trans k) (k '' R) C := by
    rw [plugSurface_eq, plugSurface_eq, image_union, image_prodCongr_refl, image_image]
    rfl
  rw [plug_homMk, hk.isInner.isTrack_prod.move_homMk]
  simp only [this, plug_homMk]

end Image

/-! ### Coordinates -/

/-- Plugging depends only on the values of the homeomorphism on the disc. -/
theorem Plugs.congr {g' : ℂ ≃ₜ ℂ} (h : EqOn g g' (closedBall 0 1)) (hS : Plugs g R S₀ S) :
    Plugs g' R S₀ S where
  image_subset := h.image_eq ▸ hS.image_subset
  disjoint := (h.mono ball_subset_closedBall).image_eq ▸ hS.disjoint
  curve_eq := (h.mono S₀.subset_closedBall).image_eq ▸ hS.curve_eq

theorem plug_congr {g' : ℂ ≃ₜ ℂ} (h : EqOn g g' (closedBall 0 1)) (f : S₀ ⟶ T₀) :
    plug (hS.congr h) (hT.congr h) f = plug hS hT f := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk f
  have : plugSurface g' R C = plugSurface g R C := by
    rw [plugSurface_eq, plugSurface_eq]
    congr 1
    exact image_congr fun p hp => Prod.ext (h (hC.subset_solidCylinder hp).1).symm rfl
  simp only [plug_homMk, this]

/-- A smoothing that is radial near the boundary of the image of the disc is plugged. -/
theorem exists_plugs_of_radial (S : DiskCob3 B) (hB : B₀.Finite) (hB' : B₀ ⊆ sphere 0 1)
    (hg : g '' closedBall 0 1 ⊆ ball 0 1)
    (h : ∃ r < 1, ∀ w : ℂ, r < ‖w‖ → ‖w‖ ≤ 1 → (g w ∈ S.curve ↔ w ∈ rays B₀)) :
    ∃ S₀ : DiskCob3 B₀, S₀.curve = g ⁻¹' S.curve ∩ closedBall 0 1 ∧
      Plugs g (S.curve \ g '' ball 0 1) S₀ S := by
  refine ⟨⟨g ⁻¹' S.curve ∩ closedBall 0 1, isSmoothing_of_radial hB hB' ?_ inter_subset_right ?_
    ?_⟩, rfl, hg, disjoint_sdiff_left, ?_⟩
  · exact (S.isCompact.isClosed.preimage g.continuous).inter isClosed_closedBall
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, fun w hw hw' => (and_iff_left (mem_closedBall_zero_iff.2 hw')).trans (h w hw hw')⟩
  · intro w hw hw'
    have h1 := (S.isFlat _ hw.1
      (mem_ball_zero_iff.1 (hg (mem_image_of_mem g hw.2)))).image_homeomorph g.symm
    rw [g.symm_apply_apply, g.image_symm] at h1
    refine h1.of_inter_eq isOpen_ball (mem_ball_zero_iff.2 hw') ?_
    ext v
    exact and_congr_left fun hv => (and_iff_left (ball_subset_closedBall hv)).symm
  · ext z
    obtain ⟨w, rfl⟩ := g.surjective z
    rw [mem_union, mem_sdiff, g.injective.mem_set_image, g.injective.mem_set_image]
    refine ⟨fun hz => ?_, fun hz => hz.elim (fun hz => hz.1) fun hz => hz.1⟩
    by_cases hw : w ∈ ball 0 1
    · exact Or.inr ⟨hz, ball_subset_closedBall hw⟩
    · exact Or.inl ⟨hz, hw⟩

/-- A smoothing can be plugged in two steps. -/
theorem Plugs.trans {B₁ : Set ℂ} {S₁ : DiskCob3 B₁} {f : ℂ ≃ₜ ℂ} {Q : Set ℂ}
    (h : Plugs f Q S₁ S₀) (hS : Plugs g R S₀ S) : Plugs (f.trans g) (R ∪ g '' Q) S₁ S where
  image_subset := by
    rw [image_trans]
    exact (image_mono (h.image_subset.trans ball_subset_closedBall)).trans hS.image_subset
  disjoint := by
    rw [image_trans]
    exact (hS.disjoint.mono_right (image_mono ((image_mono ball_subset_closedBall).trans
      h.image_subset))).union_left ((disjoint_image_iff g.injective).2 h.disjoint)
  curve_eq := by rw [hS.curve_eq, h.curve_eq, image_union, image_trans, union_assoc]

theorem plug_plug {B₁ : Set ℂ} {S₁ T₁ : DiskCob3 B₁} {f : ℂ ≃ₜ ℂ} {Q : Set ℂ}
    (h : Plugs f Q S₁ S₀) (h' : Plugs f Q T₁ T₀) (x : S₁ ⟶ T₁) :
    plug hS hT (plug h h' x) = plug (h.trans hS) (h'.trans hT) x := by
  obtain ⟨C, hC, rfl⟩ := exists_eq_homMk x
  have : plugSurface g R (plugSurface f Q C) = plugSurface (f.trans g) (R ∪ g '' Q) C := by
    rw [plugSurface_eq, plugSurface_eq, plugSurface_eq, image_union, image_prodCongr_refl,
      image_image, union_prod, union_assoc, union_comm (R ×ˢ _)]
    rfl
  simp only [plug_homMk, this]

end BarNatan.DiskCob3
