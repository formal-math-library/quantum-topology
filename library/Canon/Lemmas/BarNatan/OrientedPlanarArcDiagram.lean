/-
Oriented planar arc diagrams: records, renaming closed arcs and regions, classes.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.BarNatan.RegionSubstUnique
import Canon.Lemmas.BarNatan.RegionTree

/-!
# Records of oriented planar arc diagrams and their classes

Being records of one oriented planar arc diagram is an equivalence relation, and two records
give the same oriented planar arc diagram exactly when they differ by the numbering of their
closed arcs and regions.  Whether a record is a record of the result of placing oriented diagrams
into the holes of an oriented diagram does not depend on the records chosen, and the result is
unique.

## Main results

* `BarNatan.OrientedPlanarArcCode.Iso.refl`, `BarNatan.OrientedPlanarArcCode.Iso.symm`,
  `BarNatan.OrientedPlanarArcCode.Iso.trans`: being records of one oriented diagram is an
  equivalence relation.
* `BarNatan.OrientedPlanarArcCode.exists_iso_mk_of_iso`: the records over a record without
  directions are given, up to renaming, by the regions on the left of its closed arcs.
* `BarNatan.OrientedPlanarArcCode.IsSubst.iso`: two records of the result of placing oriented
  diagrams into holes are records of one oriented diagram.
* `BarNatan.OrientedPlanarArcCode.IsSubst.of_iso`,
  `BarNatan.OrientedPlanarArcCode.IsSubst.of_iso_right`: other records have the same results.
* `BarNatan.OrientedPlanarArcDiagram.mk_eq_mk_iff`: two records have the same class exactly when
  they are records of one oriented diagram.
* `BarNatan.OrientedPlanarArcDiagram.isSubst_mk_iff`: the classes of records are related exactly
  when the records are.
* `BarNatan.OrientedPlanarArcDiagram.IsSubst.unique`: the result of placing oriented diagrams
  into the holes of an oriented diagram is unique.
* `BarNatan.OrientedPlanarArcDiagram.IsSubst.toPlanarArcDiagram_isSubst`: forgetting the
  directions is compatible with placing diagrams into holes.
-/

namespace BarNatan

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The wiring diagram of a record: the arcs between marked points and the number of closed
arcs. -/
abbrev toArcDiagram (D : OrientedPlanarArcCode ι ss s) :
    ArcDiagram ι (fun i => (ss i).length) s.length :=
  D.toPlanarArcCode.toArcDiagram

/-- The number of regions of a record. -/
abbrev regions (D : OrientedPlanarArcCode ι ss s) : ℕ :=
  D.toPlanarArcCode.regions

/-- The region that borders the piece of circle ending at a marked point. -/
abbrev region (D : OrientedPlanarArcCode ι ss s) :
    ArcEnd ι (fun i => (ss i).length) s.length → Fin D.regions :=
  D.toPlanarArcCode.region

/-- The two regions on the two sides of a closed arc. -/
abbrev sides (D : OrientedPlanarArcCode ι ss s) :
    Fin D.toArcDiagram.loops → Sym2 (Fin D.regions) :=
  D.toPlanarArcCode.sides

/-- A record of an oriented planar arc diagram is a record of the same diagram as itself. -/
theorem Iso.refl (D : OrientedPlanarArcCode ι ss s) : D.Iso D :=
  ⟨Equiv.refl _, Equiv.refl _, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun l => (congrFun Sym2.map_id' (D.toPlanarArcCode.sides l)).symm⟩, fun _ => rfl⟩

/-- Being records of one oriented planar arc diagram is symmetric. -/
theorem Iso.symm {D D' : OrientedPlanarArcCode ι ss s} (h : D.Iso D') : D'.Iso D := by
  obtain ⟨eL, eR, h, hl⟩ := h
  refine ⟨eL.symm, eR.symm, ⟨fun x => (h.pair x).symm, fun x => ?_, fun c => ?_, fun l => ?_⟩,
    fun l => ?_⟩
  · rw [h.region x, Equiv.symm_apply_apply]
  · rw [h.base c, Equiv.symm_apply_apply]
  · have h1 := h.sides (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Sym2.map_map]
    simp
  · have h1 := hl (eL.symm l)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, Equiv.symm_apply_apply]

/-- Being records of one oriented planar arc diagram is transitive. -/
theorem Iso.trans {D D' D'' : OrientedPlanarArcCode ι ss s} (h : D.Iso D') (h' : D'.Iso D'') :
    D.Iso D'' := by
  obtain ⟨eL, eR, h, hl⟩ := h
  obtain ⟨eL', eR', h', hl'⟩ := h'
  refine ⟨eL.trans eL', eR.trans eR', ⟨fun x => (h'.pair x).trans (h.pair x), fun x => ?_,
    fun c => ?_, fun l => ?_⟩, fun l => ?_⟩
  · rw [h'.region x, h.region x]
    rfl
  · rw [h'.base c, h.base c]
    rfl
  · have h1 := h'.sides (eL l)
    rw [h.sides l, Sym2.map_map] at h1
    exact h1
  · have h1 := hl' (eL l)
    rw [hl l] at h1
    exact h1

/-- Being records of one oriented planar arc diagram is an equivalence relation. -/
theorem iso_equivalence : Equivalence (Iso (ι := ι) (ss := ss) (s := s)) :=
  ⟨Iso.refl, Iso.symm, Iso.trans⟩

/-- A record without closed arcs carries no more than its record without directions: two such
records are records of one oriented diagram as soon as they are records of one planar arc
diagram. -/
theorem iso_of_loops_eq_zero {D D' : OrientedPlanarArcCode ι ss s}
    (h0 : D.toPlanarArcCode.toArcDiagram.loops = 0)
    (h : D.toPlanarArcCode.Iso D'.toPlanarArcCode) : D.Iso D' := by
  obtain ⟨eL, eR, h⟩ := h
  exact ⟨eL, eR, h, fun l => (Fin.cast h0 l).elim0⟩

/-- A record whose record without directions is another record `C` of the same planar arc
diagram is a record of the same oriented diagram as `C` with suitable regions on the left of its
closed arcs: over a record without directions, the records are given, up to renaming, by the
regions on the left of the closed arcs. -/
theorem exists_iso_mk_of_iso (D : OrientedPlanarArcCode ι ss s)
    (C : PlanarArcCode ι (fun i => (ss i).length) s.length) (h : D.toPlanarArcCode.Iso C) :
    ∃ (left : Fin C.toArcDiagram.loops → Fin C.regions) (hm : ∀ l, left l ∈ C.sides l)
      (ho : C.toArcDiagram.IsOrientedBy ss s), D.Iso (mk C left hm ho) := by
  have hw := h.toArcDiagram_eq
  obtain ⟨eL, eR, r⟩ := h
  refine ⟨fun l' => eR (D.left (eL.symm l')), fun l' => ?_, hw ▸ D.oriented, eL, eR, r,
    fun l => ?_⟩
  · have h1 := r.sides (eL.symm l')
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact Sym2.mem_map.2 ⟨_, D.left_mem _, rfl⟩
  · change eR (D.left (eL.symm (eL l))) = _
    rw [Equiv.symm_apply_apply]
    rfl

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- A record of the result of placing oriented diagrams into the holes of an oriented diagram
is, without the directions of the closed arcs, a record of the result of placing the diagrams
without directions. -/
theorem IsSubst.toPlanarArcCode_isSubst {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) :
    D.toPlanarArcCode.IsSubst (fun i => (E i).toPlanarArcCode) τ F.toPlanarArcCode :=
  ⟨h.1, h.2.imp fun _ hJ => hJ.1⟩

/-- Two records of the result of placing oriented diagrams into the holes of an oriented
diagram are records of one oriented diagram: the directions of the closed curves that appear are
determined. -/
theorem IsSubst.iso {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) (h' : D.IsSubst E τ F') : F.Iso F' := by
  obtain ⟨code, J, g, hl⟩ := h
  obtain ⟨code', J', g', hl'⟩ := h'
  choose c hc using g.surjective
  have hφ : ∀ u, J' (c (J u)) = J' u := fun u => g.apply_eq_of_apply_eq g' (hc (J u))
  have hbij : Function.Bijective fun r => J' (c r) := by
    constructor
    · intro r r' hr
      have h1 := g'.apply_eq_of_apply_eq g hr
      rwa [hc, hc] at h1
    · intro r'
      obtain ⟨u, hu⟩ := g'.surjective r'
      exact ⟨J u, (hφ u).trans hu⟩
  have heR : ∀ u, Equiv.ofBijective _ hbij (J u) = J' u := hφ
  generalize Equiv.ofBijective _ hbij = eR at heR
  have key : ∀ l, ∃ l', F'.toPlanarArcCode.sides l' = (F.toPlanarArcCode.sides l).map eR ∧
      F'.left l' = eR (F.left l) := by
    intro l
    rcases (hl (F.toPlanarArcCode.sides l) (F.left l)).1 ⟨l, rfl, rfl⟩ with
      ⟨l₁, h₁, h₂⟩ | ⟨i, l₁, h₁, h₂⟩ | ⟨i, p, hp, hst, h₁, h₂⟩
    · refine (hl' _ _).2 (Or.inl ⟨l₁, ?_, ?_⟩)
      · rw [← h₁, Sym2.map_map]
        exact congrArg (fun f => Sym2.map f (D.toPlanarArcCode.sides l₁))
          (funext fun a => (heR (Sum.inl a)).symm)
      · rw [← h₂, heR]
    · refine (hl' _ _).2 (Or.inr (Or.inl ⟨i, l₁, ?_, ?_⟩))
      · rw [← h₁, Sym2.map_map]
        exact congrArg (fun f => Sym2.map f ((E i).toPlanarArcCode.sides l₁))
          (funext fun b => (heR (Sum.inr ⟨i, b⟩)).symm)
      · rw [← h₂, heR]
    · refine (hl' _ _).2 (Or.inr (Or.inr ⟨i, p, hp, hst, ?_, ?_⟩))
      · rw [← h₁, Sym2.map_mk, heR, heR]
      · rw [← h₂, heR]
  choose ψ hψ hψl using key
  have hψbij : Function.Bijective ψ := by
    constructor
    · intro l₁ l₂ h12
      have h1 : (F.toPlanarArcCode.sides l₁).map eR = (F.toPlanarArcCode.sides l₂).map eR := by
        rw [← hψ l₁, ← hψ l₂, h12]
      exact F.toPlanarArcCode.sides_injective (Sym2.map.injective eR.injective h1)
    · intro l'
      obtain ⟨l, h1⟩ := g'.exists_sides_eq_map g (e := eR.symm)
        (fun u => by rw [← heR u, Equiv.symm_apply_apply]) l'
      refine ⟨l, F'.toPlanarArcCode.sides_injective ?_⟩
      rw [hψ l, h1, Sym2.map_map]
      simp
  refine ⟨Equiv.ofBijective ψ hψbij, eR, ⟨fun x => congrArg
    (fun A : ArcDiagram _ _ _ => A.pair x) (code'.trans code.symm), fun x => ?_, fun b => ?_, hψ⟩,
      hψl⟩
  · rcases x with q | ⟨b, p⟩
    · rw [g'.region_outer, g.region_outer, heR]
    · rw [g'.region_hole, g.region_hole, heR]
  · rcases b with _ | b
    · rw [g'.base_outer, g.base_outer, heR]
    · rw [g'.base_hole, g.base_hole, heR]

/-- Another record of the result of placing oriented diagrams into the holes of an oriented
diagram is a record of the result. -/
theorem IsSubst.of_iso_right {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (hF : F.Iso F') (h : D.IsSubst E τ F) : D.IsSubst E τ F' := by
  obtain ⟨eL, eR, r, rl⟩ := hF
  obtain ⟨hw, J, g, hl⟩ := h
  refine ⟨(PlanarArcCode.Iso.toArcDiagram_eq ⟨eL, eR, r⟩).symm.trans hw, fun a => eR (J a),
    g.of_isRenaming_right r, fun e' r' => ?_⟩
  have hside : (∃ l', F'.toPlanarArcCode.sides l' = e' ∧ F'.left l' = r') ↔
      ∃ l, F.toPlanarArcCode.sides l = e'.map eR.symm ∧ F.left l = eR.symm r' := by
    constructor
    · rintro ⟨l', rfl, rfl⟩
      refine ⟨eL.symm l', ?_, ?_⟩
      · have h1 := r.sides (eL.symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Sym2.map_map]
        simp
      · have h1 := rl (eL.symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Equiv.symm_apply_apply]
    · rintro ⟨l, h1, h2⟩
      refine ⟨eL l, ?_, ?_⟩
      · rw [r.sides l, h1, Sym2.map_map]
        simp
      · rw [rl l, h2, Equiv.apply_symm_apply]
  rw [hside, hl (e'.map eR.symm) (eR.symm r')]
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine exists_congr fun l => and_congr ?_ (Equiv.eq_symm_apply eR)
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_map]
    rfl
  · refine exists_congr fun i => exists_congr fun l => and_congr ?_ (Equiv.eq_symm_apply eR)
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_map]
    rfl
  · refine exists_congr fun i => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (Equiv.eq_symm_apply eR)
    rw [← sym2_map_equiv_eq_iff eR, Sym2.map_mk]

/-- Other records of an oriented diagram and of the oriented diagrams placed into its holes have
the same results. -/
theorem IsSubst.of_iso {D D' : OrientedPlanarArcCode ι ss s}
    {E E' : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (hD : D.Iso D') (hE : ∀ i, (E i).Iso (E' i)) (h : D.IsSubst E τ F) : D'.IsSubst E' τ F := by
  have hDw : D'.toPlanarArcCode.toArcDiagram = D.toPlanarArcCode.toArcDiagram :=
    hD.toPlanarArcCode_iso.toArcDiagram_eq.symm
  have hEw : (fun i => (E' i).toPlanarArcCode.toArcDiagram) =
      fun i => (E i).toPlanarArcCode.toArcDiagram :=
    funext fun i => (hE i).toPlanarArcCode_iso.toArcDiagram_eq.symm
  obtain ⟨eL, eR, r, rl⟩ := hD
  choose eLi eRi ri rli using hE
  obtain ⟨hw, J, g, hl⟩ := h
  refine ⟨by rw [hw, hDw, hEw], _, g.of_isRenaming r ri, fun e r' => ?_⟩
  have hρl : ∀ a, PlanarArcCode.substRegionEquiv (D := D.toPlanarArcCode)
      (D' := D'.toPlanarArcCode) (E := fun i => (E i).toPlanarArcCode)
      (E' := fun i => (E' i).toPlanarArcCode) eR eRi (Sum.inl (eR a)) = Sum.inl a := fun a => by
    change Sum.inl (eR.symm (eR a)) = _
    rw [Equiv.symm_apply_apply]
  have hρr : ∀ i b, PlanarArcCode.substRegionEquiv (D := D.toPlanarArcCode)
      (D' := D'.toPlanarArcCode) (E := fun i => (E i).toPlanarArcCode)
      (E' := fun i => (E' i).toPlanarArcCode) eR eRi (Sum.inr ⟨i, eRi i b⟩) = Sum.inr ⟨i, b⟩ :=
    fun i b => by
      change Sum.inr (⟨i, (eRi i).symm (eRi i b)⟩ :
        Σ i, Fin (E i).toPlanarArcCode.regions) = _
      rw [Equiv.symm_apply_apply]
  rw [hl e r']
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨l, rfl, rfl⟩
      refine ⟨eL l, ?_, ?_⟩
      · rw [r.sides l, Sym2.map_map]
        exact congrFun (congrArg Sym2.map (funext fun a => congrArg J (hρl a))) _
      · rw [rl l, hρl]
    · rintro ⟨l', rfl, rfl⟩
      refine ⟨eL.symm l', ?_, ?_⟩
      · have h1 := r.sides (eL.symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Sym2.map_map]
        exact congrFun (congrArg Sym2.map (funext fun a => (congrArg J (hρl a)).symm)) _
      · have h1 := rl (eL.symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, hρl]
  · constructor
    · rintro ⟨i, l, rfl, rfl⟩
      refine ⟨i, eLi i l, ?_, ?_⟩
      · rw [(ri i).sides l, Sym2.map_map]
        exact congrFun (congrArg Sym2.map (funext fun b => congrArg J (hρr i b))) _
      · rw [rli i l, hρr]
    · rintro ⟨i, l', rfl, rfl⟩
      refine ⟨i, (eLi i).symm l', ?_, ?_⟩
      · have h1 := (ri i).sides ((eLi i).symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, Sym2.map_map]
        exact congrFun (congrArg Sym2.map (funext fun b => (congrArg J (hρr i b)).symm)) _
      · have h1 := rli i ((eLi i).symm l')
        rw [Equiv.apply_symm_apply] at h1
        rw [h1, hρr]
  · refine exists_congr fun i => exists_congr fun p => ?_
    simp only [hDw, hEw, r.region, hρl, ← r.pair]

end OrientedPlanarArcCode

namespace OrientedPlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- Two records have the same class exactly when they are records of one oriented diagram. -/
theorem mk_eq_mk_iff {D D' : OrientedPlanarArcCode ι ss s} : mk D = mk D' ↔ D.Iso D' :=
  ⟨fun h => (OrientedPlanarArcCode.iso_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every oriented planar arc diagram has a record. -/
theorem exists_mk (D : OrientedPlanarArcDiagram ι ss s) :
    ∃ d : OrientedPlanarArcCode ι ss s, mk d = D :=
  Quot.exists_rep D

/-- The planar arc diagram without directions of the class of a record is the class of the
record without directions. -/
theorem toPlanarArcDiagram_mk (D : OrientedPlanarArcCode ι ss s) :
    (mk D).toPlanarArcDiagram = PlanarArcDiagram.mk D.toPlanarArcCode :=
  rfl

/-- The wiring diagram of the class of a record is the wiring diagram of the record. -/
theorem toArcDiagram_mk (D : OrientedPlanarArcCode ι ss s) :
    (mk D).toArcDiagram = D.toPlanarArcCode.toArcDiagram :=
  rfl

/-- The arcs between marked points of an oriented planar arc diagram can be drawn disjointly. -/
theorem planar (D : OrientedPlanarArcDiagram ι ss s) : D.toArcDiagram.IsDrawable :=
  D.toPlanarArcDiagram.planar

/-- The arcs between marked points of an oriented planar arc diagram can be directed as the
strings prescribe. -/
theorem oriented (D : OrientedPlanarArcDiagram ι ss s) : D.toArcDiagram.IsOrientedBy ss s := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  exact d.oriented

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The classes of records are related by placing oriented diagrams into holes exactly when the
records are: the relation does not depend on the records chosen. -/
theorem isSubst_mk_iff {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s} :
    (mk D).IsSubst (fun i => mk (E i)) τ (mk F) ↔ D.IsSubst E τ F := by
  constructor
  · rintro ⟨d, e, f, hd, he, hf, h⟩
    exact (h.of_iso (mk_eq_mk_iff.1 hd) fun i => mk_eq_mk_iff.1 (he i)).of_iso_right
      (mk_eq_mk_iff.1 hf)
  · exact fun h => ⟨D, E, F, rfl, fun _ => rfl, rfl, h⟩

/-- The result of placing oriented diagrams into the holes of an oriented diagram is unique. -/
theorem IsSubst.unique {D : OrientedPlanarArcDiagram ι ss s}
    {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F F' : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) (h' : D.IsSubst E τ F') : F = F' := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain ⟨d', e', f', hd', he', rfl, h'⟩ := h'
  have h'' := h'.of_iso (mk_eq_mk_iff.1 hd') fun i => mk_eq_mk_iff.1 ((he' i).trans (he i).symm)
  exact mk_eq_mk_iff.2 (h.iso h'')

/-- The result of placing oriented diagrams into the holes of an oriented diagram is, when the
directions are forgotten, the result of placing the diagrams without directions. -/
theorem IsSubst.toPlanarArcDiagram_isSubst {D : OrientedPlanarArcDiagram ι ss s}
    {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) :
    D.toPlanarArcDiagram.IsSubst (fun i => (E i).toPlanarArcDiagram) τ F.toPlanarArcDiagram := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  exact ⟨d.toPlanarArcCode, fun i => (e i).toPlanarArcCode, f.toPlanarArcCode, rfl,
    fun i => congrArg toPlanarArcDiagram (he i), rfl, h.toPlanarArcCode_isSubst⟩

end OrientedPlanarArcDiagram

end BarNatan
