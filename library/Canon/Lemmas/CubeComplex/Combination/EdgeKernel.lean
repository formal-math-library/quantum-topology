/-
Transfer of the kernels of cores.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Kernel

/-!
# Kernels along maps of systems

An injective map of halfspace systems that respects separation and covers a convex set, with a
map of the groups acting, carries the kernel of the set to that of its image. Restriction to a
convex set with a subgroup is a case, and so is translation by an element; hence the two sides
of an edge of a tree see one kernel.

## Main results

* `CubeComplex.ExactCover.SystemMap.isColouring_iff`
* `CubeComplex.ExactCover.SystemMap.map_coreKernel`
-/

open MulAction
open scoped Classical

namespace CubeComplex.ExactCover

open HalfspaceSystem

variable {G V P Γ W Q : Type*} [Group G] [MulAction G V] [MulAction G P] [Group Γ] [MulAction Γ W]
  [MulAction Γ Q]

/-- An injective equivariant map of systems onto a set of vertices, respecting separation. -/
structure SystemMap (X' : HalfspaceSystem W Q) (X : HalfspaceSystem V P) (φ : Γ →* G)
    (ι : W → V) (σ : Q → P) : Prop where
  /-- The map of vertices is injective. -/
  injective_vertex : Function.Injective ι
  /-- The map of hyperplanes is injective. -/
  injective_wall : Function.Injective σ
  /-- The map of groups is injective. -/
  injective_group : Function.Injective φ
  /-- The map of vertices is equivariant. -/
  map_smul : ∀ γ v, ι (γ • v) = φ γ • ι v
  /-- The map of hyperplanes is equivariant. -/
  map_smul_wall : ∀ γ q, σ (γ • q) = φ γ • σ q
  /-- Separation is respected. -/
  side_ne_iff : ∀ q v w, X'.side q v ≠ X'.side q w ↔ X.side (σ q) (ι v) ≠ X.side (σ q) (ι w)
  /-- Hyperplanes separating images are images. -/
  exists_wall : ∀ v w p, X.side p (ι v) ≠ X.side p (ι w) → p ∈ Set.range σ

namespace SystemMap

variable {X' : HalfspaceSystem W Q} {X : HalfspaceSystem V P} {φ : Γ →* G} {ι : W → V}
  {σ : Q → P} (f : SystemMap X' X φ ι σ)
include f

/-- Steps go to steps and come from steps. -/
theorem step_iff {v w : W} {q : Q} : X.Step (ι v) (σ q) (ι w) ↔ X'.Step v q w := by
  refine ⟨fun h r => ?_, fun h p => ?_⟩
  · rw [f.side_ne_iff, h (σ r), f.injective_wall.eq_iff]
  · refine ⟨fun hp => ?_, fun hp => hp ▸ (f.side_ne_iff q v w).1 h.side_ne⟩
    obtain ⟨r, rfl⟩ := f.exists_wall v w p hp
    rw [(h r).1 ((f.side_ne_iff r v w).2 hp)]

/-- A step between images comes from a step. -/
theorem exists_step {v w : W} {p : P} (h : X.Step (ι v) p (ι w)) :
    ∃ q, σ q = p ∧ X'.Step v q w := by
  obtain ⟨q, rfl⟩ := f.exists_wall v w p h.side_ne
  exact ⟨q, rfl, f.step_iff.1 h⟩

/-- Paths go to paths. -/
theorem isPath_map {v w : W} {l : List Q} (h : X'.IsPath v l w) :
    X.IsPath (ι v) (l.map σ) (ι w) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (f.step_iff.2 hs) ih

/-- A side goes to the same or the opposite side. -/
theorem exists_side_eq (q : Q) :
    (∀ v, X'.side q v = X.side (σ q) (ι v)) ∨ ∀ v, X'.side q v = !X.side (σ q) (ι v) := by
  by_contra h
  simp only [not_or, not_forall] at h
  obtain ⟨⟨v, hv⟩, w, hw⟩ := h
  have := f.side_ne_iff q v w
  revert hv hw this
  cases X'.side q v <;> cases X'.side q w <;> cases X.side (σ q) (ι v) <;>
    cases X.side (σ q) (ι w) <;> simp

/-- Crossing hyperplanes go to crossing ones. -/
theorem crosses_map {q r : Q} (h : X'.Crosses q r) : X.Crosses (σ q) (σ r) := by
  intro a b
  rcases f.exists_side_eq q with hq | hq <;> rcases f.exists_side_eq r with hr | hr
  · obtain ⟨v, h₁, h₂⟩ := h a b
    exact ⟨ι v, hq v ▸ h₁, hr v ▸ h₂⟩
  · obtain ⟨v, h₁, h₂⟩ := h a (!b)
    exact ⟨ι v, hq v ▸ h₁, Bool.not_inj (hr v ▸ h₂)⟩
  · obtain ⟨v, h₁, h₂⟩ := h (!a) b
    exact ⟨ι v, Bool.not_inj (hq v ▸ h₁), hr v ▸ h₂⟩
  · obtain ⟨v, h₁, h₂⟩ := h (!a) (!b)
    exact ⟨ι v, Bool.not_inj (hq v ▸ h₁), Bool.not_inj (hr v ▸ h₂)⟩

variable {Y : Set V} (hY : X.IsConvex Y) (hrange : Y ⊆ Set.range ι)

include hY hrange in
/-- Hyperplanes cutting the set and crossing cross in the source. -/
theorem crosses_of_cuts {q r : Q} (hq : X.CutsSet Y (σ q)) (hr : X.CutsSet Y (σ r))
    (h : X.Crosses (σ q) (σ r)) : X'.Crosses q r := by
  have meets : ∀ {p : P}, X.CutsSet Y p → ∀ s, (Y ∩ {v | X.side p v = s}).Nonempty := by
    rintro p ⟨v, hv, w, hw, hne⟩ s
    by_cases e : X.side p v = s
    · exact ⟨v, hv, e⟩
    · refine ⟨w, hw, ?_⟩
      revert hne e
      show _ → _ → X.side p w = s
      cases X.side p v <;> cases X.side p w <;> cases s <;> simp
  have key : ∀ a b, ∃ v : W, X.side (σ q) (ι v) = a ∧ X.side (σ r) (ι v) = b := by
    intro a b
    obtain ⟨x, hab⟩ := h a b
    obtain ⟨y, ⟨hy, hya⟩, hyb⟩ := exists_mem_inter_three hY (isConvex_halfspace (σ q) a)
      (isConvex_halfspace (σ r) b) (meets hq a) ⟨x, hab.1, hab.2⟩ (meets hr b)
    obtain ⟨v, rfl⟩ := hrange hy
    exact ⟨v, hya, hyb⟩
  intro a b
  rcases f.exists_side_eq q with eq | eq <;> rcases f.exists_side_eq r with er | er
  · obtain ⟨v, h₁, h₂⟩ := key a b
    exact ⟨v, by rw [eq, h₁], by rw [er, h₂]⟩
  · obtain ⟨v, h₁, h₂⟩ := key a (!b)
    exact ⟨v, by rw [eq, h₁], by rw [er, h₂, Bool.not_not]⟩
  · obtain ⟨v, h₁, h₂⟩ := key (!a) b
    exact ⟨v, by rw [eq, h₁, Bool.not_not], by rw [er, h₂]⟩
  · obtain ⟨v, h₁, h₂⟩ := key (!a) (!b)
    exact ⟨v, by rw [eq, h₁, Bool.not_not], by rw [er, h₂, Bool.not_not]⟩

include hrange in
/-- The hyperplanes cutting the set are the images of those cutting its preimage. -/
theorem cuts_iff {q : Q} : X.CutsSet Y (σ q) ↔ X'.CutsSet (ι ⁻¹' Y) q := by
  constructor
  · rintro ⟨v, hv, w, hw, hne⟩
    obtain ⟨v, rfl⟩ := hrange hv
    obtain ⟨w, rfl⟩ := hrange hw
    exact ⟨v, hv, w, hw, (f.side_ne_iff q v w).2 hne⟩
  · rintro ⟨v, hv, w, hw, hne⟩
    exact ⟨ι v, hv, ι w, hw, (f.side_ne_iff q v w).1 hne⟩

include hrange in
/-- A hyperplane cutting the set is an image. -/
theorem mem_range_of_cuts {p : P} (h : X.CutsSet Y p) : p ∈ Set.range σ := by
  obtain ⟨v, hv, w, hw, hne⟩ := h
  obtain ⟨v, rfl⟩ := hrange hv
  obtain ⟨w, rfl⟩ := hrange hw
  exact f.exists_wall v w p hne

variable (J : Subgroup Γ)

/-- Orbits go to orbits. -/
theorem image_orbit (q : Q) : σ '' orbit J q = orbit (J.map φ) (σ q) := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
    exact ⟨⟨φ j, Subgroup.mem_map_of_mem φ hj⟩, (f.map_smul_wall j q).symm⟩
  · rintro ⟨⟨_, j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨j, hj⟩, rfl⟩, f.map_smul_wall j q⟩

include hrange in
/-- The colours of an image are the images of the colours. -/
theorem classColour_map (M : Set (Set P)) (q : Q) :
    classColour X Y (J.map φ) M (σ q) =
      (classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} q).map (σ '' ·) := by
  rw [classColour, classColour, f.cuts_iff hrange, ← f.image_orbit]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> rfl

include hrange in
/-- Equal colours of images are equal colours. -/
theorem classColour_eq_iff (M : Set (Set P)) (q r : Q) :
    classColour X Y (J.map φ) M (σ q) = classColour X Y (J.map φ) M (σ r) ↔
      classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} q =
        classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} r := by
  rw [f.classColour_map hrange, f.classColour_map hrange]
  exact (Option.map_injective f.injective_wall.image_injective).eq_iff

include hrange in
/-- An image has a colour when the hyperplane has one. -/
theorem classColour_ne_none_iff (M : Set (Set P)) (q : Q) :
    classColour X Y (J.map φ) M (σ q) ≠ none ↔
      classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} q ≠ none := by
  rw [f.classColour_map hrange, ne_eq, Option.map_eq_none_iff]

/-- Every set of colours of the source is one of the image. -/
theorem exists_colours (M' : Set (Set Q)) :
    {c : Set Q | σ '' c ∈ (σ '' ·) '' M'} = M' := by
  ext c
  exact f.injective_wall.image_injective.mem_set_image

include hY hrange in
/-- The classes colour the image exactly when they colour the source. -/
theorem isColouring_iff :
    (∀ M, X.IsColouring Y (classColour X Y (J.map φ) M)) ↔
      ∀ M, X'.IsColouring (ι ⁻¹' Y) (classColour X' (ι ⁻¹' Y) J M) := by
  constructor
  · intro h M'
    rw [← f.exists_colours M']
    set M := (σ '' ·) '' M'
    refine ⟨fun v hv w hw w' hw' q q' hq hq' hne he => f.injective_wall ?_,
      fun v hv w hw w' hw' q q' p p' hq hq' hne hne' hd hcr he he' => ?_⟩
    · exact (h M).unique _ hv _ hw _ hw' _ _ (f.step_iff.2 hq) (f.step_iff.2 hq')
        ((f.classColour_ne_none_iff hrange J M q).2 hne)
        ((f.classColour_eq_iff hrange J M q q').2 he)
    · have hcr' := (h M).crosses _ hv _ hw _ hw' _ _ _ _ (f.step_iff.2 hq) (f.step_iff.2 hq')
        ((f.classColour_ne_none_iff hrange J M q).2 hne)
        ((f.classColour_ne_none_iff hrange J M q').2 hne')
        (mt (f.classColour_eq_iff hrange J M q q').1 hd) (f.crosses_map hcr)
        ((f.classColour_eq_iff hrange J M q p).2 he) ((f.classColour_eq_iff hrange J M q' p').2 he')
      exact f.crosses_of_cuts hY hrange ((f.step_iff.2 hq).cutsSet hv hw)
        ((f.step_iff.2 hq').cutsSet hv hw') hcr'
  · intro h M
    refine ⟨fun v hv w hw w' hw' q q' hq hq' hne he => ?_,
      fun v hv w hw w' hw' q q' p p' hq hq' hne hne' hd hcr he he' => ?_⟩
    all_goals
      obtain ⟨v, rfl⟩ := hrange hv
      obtain ⟨w, rfl⟩ := hrange hw
      obtain ⟨w', rfl⟩ := hrange hw'
      obtain ⟨r, rfl, hr⟩ := f.exists_step hq
      obtain ⟨r', rfl, hr'⟩ := f.exists_step hq'
    · exact congrArg σ ((h _).unique v hv w hw w' hw' r r' hr hr'
        ((f.classColour_ne_none_iff hrange J M r).1 hne)
        ((f.classColour_eq_iff hrange J M r r').1 he))
    · have hp : classColour X Y (J.map φ) M p ≠ none := he ▸ hne
      have hp' : classColour X Y (J.map φ) M p' ≠ none := he' ▸ hne'
      rw [classColour_ne_none] at hp hp'
      obtain ⟨p, rfl⟩ := f.mem_range_of_cuts hrange hp.1
      obtain ⟨p', rfl⟩ := f.mem_range_of_cuts hrange hp'.1
      exact f.crosses_map ((h _).crosses v hv w hw w' hw' r r' p p' hr hr'
        ((f.classColour_ne_none_iff hrange J M r).1 hne)
        ((f.classColour_ne_none_iff hrange J M r').1 hne')
        (mt (f.classColour_eq_iff hrange J M r r').2 hd)
        (f.crosses_of_cuts hY hrange hp.1 hp'.1 hcr)
        ((f.classColour_eq_iff hrange J M r p).1 he) ((f.classColour_eq_iff hrange J M r' p').1 he'))

include hrange in
/-- Walks go to walks. -/
theorem colourWalk_map {M : Set (Set P)}
    (hcol : X.IsColouring Y (classColour X Y (J.map φ) M)) (l : List Q) (v : W) :
    X.colourWalk Y (classColour X Y (J.map φ) M) (l.map σ) (ι v) =
      ι (X'.colourWalk (ι ⁻¹' Y) (classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M}) l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons q l ih =>
    have e : X.colourMove Y (classColour X Y (J.map φ) M) (σ q) (ι v) =
        ι (X'.colourMove (ι ⁻¹' Y) (classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M}) q v) := by
      rcases colourMove_cases (X := X) (C := Y) (col := classColour X Y (J.map φ) M) (σ q)
        (ι v) with h | ⟨p, hv, hw, hne, hs, he⟩
      · rw [h]
        refine congrArg ι (Eq.symm ?_)
        refine colourMove_of_not fun w hw r hv hne hr he => ?_
        rw [hcol.move_eq hv hw ((f.classColour_ne_none_iff hrange J M q).2 hne) (f.step_iff.2 hr)
          ((f.classColour_eq_iff hrange J M r q).2 he)] at h
        exact hr.ne (f.injective_vertex h).symm
      · set x := X.colourMove Y (classColour X Y (J.map φ) M) (σ q) (ι v)
        obtain ⟨w, hwx⟩ := hrange hw
        rw [← hwx] at hw hs ⊢
        obtain ⟨r, rfl, hr⟩ := f.exists_step hs
        rcases colourMove_cases (X := X') (C := ι ⁻¹' Y)
            (col := classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M}) q v with
          h | ⟨r', -, hw', -, hr', he'⟩
        · exfalso
          have hex : ∃ y, v ∈ ι ⁻¹' Y ∧ y ∈ ι ⁻¹' Y ∧
              classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} q ≠ none ∧ ∃ s, X'.Step v s y ∧
                classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} s =
                  classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M} q :=
            ⟨w, hv, hw, (f.classColour_ne_none_iff hrange J M q).1 hne, r, hr,
              (f.classColour_eq_iff hrange J M r q).1 he⟩
          rw [colourMove, dif_pos hex] at h
          obtain ⟨-, -, -, s, hs', -⟩ := hex.choose_spec
          exact hs'.ne h.symm
        · rw [hwx]
          exact hcol.move_eq hv hw' hne (f.step_iff.2 hr')
            ((f.classColour_eq_iff hrange J M r' q).2 he')
    rw [List.map_cons, colourWalk_cons, colourWalk_cons, e, ih]

include hY hrange in
/-- **Transfer.** Where the classes are colourings, the map carries kernel to kernel. -/
theorem map_coreKernel (E : Subgroup Γ)
    (hcol : ∀ M, X.IsColouring Y (classColour X Y (J.map φ) M)) :
    (coreKernel X' (ι ⁻¹' Y) J E).map φ = coreKernel X Y (J.map φ) (E.map φ) := by
  rw [coreKernel, coreKernel, MonoidHom.map_closure]
  refine congrArg Subgroup.closure (Set.ext fun t => ?_)
  have hshift : ∀ M (o : W) (γ : Γ) (x : W),
      X.colourShift Y (classColour X Y (J.map φ) M) (ι o) (φ γ • ι o) (ι x) =
        ι (X'.colourShift (ι ⁻¹' Y) (classColour X' (ι ⁻¹' Y) J {c | σ '' c ∈ M}) o (γ • o) x) := by
    intro M o γ x
    rw [← f.map_smul, (hcol M).shift_eq hY
      (f.isPath_map (exists_geodesic (X := X') o (γ • o)).choose_spec.1)]
    exact f.colourWalk_map hrange J (hcol M) _ x
  constructor
  · rintro ⟨γ, ⟨hγ, hk⟩, rfl⟩
    refine ⟨Subgroup.mem_map_of_mem φ hγ, fun M o ho x hx => ?_⟩
    obtain ⟨o, rfl⟩ := hrange ho
    obtain ⟨x, rfl⟩ := hrange hx
    obtain ⟨e, he, hex⟩ := hk {c | σ '' c ∈ M} o ho x hx
    exact ⟨φ e, Subgroup.mem_map_of_mem φ he, by rw [hshift, hex, f.map_smul]⟩
  · rintro ⟨⟨γ, hγ, rfl⟩, hk⟩
    refine ⟨γ, ⟨hγ, fun M' o ho x hx => ?_⟩, rfl⟩
    obtain ⟨_, ⟨e, he, rfl⟩, hex⟩ := hk ((σ '' ·) '' M') (ι o) ho (ι x) hx
    rw [hshift, ← f.map_smul, f.exists_colours M'] at hex
    exact ⟨e, he, f.injective_vertex hex⟩

end SystemMap

end CubeComplex.ExactCover
