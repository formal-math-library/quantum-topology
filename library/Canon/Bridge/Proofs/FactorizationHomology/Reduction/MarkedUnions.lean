/-
Families of marked discs over one marked surface have unions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Cover
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.UnionLift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTuples

/-!
# Unions over a marked surface

A family of marked discs over one marked surface factors, by a covering morphism through which
continuous families glue, through the one-member family of the union of its images.

* `FactorizationHomology.Bridge.exists_markedUnionHom`: the map onto the union of the images.
* `FactorizationHomology.Bridge.markedUnionSystem`: these unions.
-/

universe w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

variable {M N : CoveredSurface.{w + 1}} {D : coveringClass.{w + 1}.Wide}

theorem index_coveredSingle_map (e : M ⟶ N) (j : Fin 1) :
    Fam.Hom.index (coveredSingle.map e).1 j = some (0 : Fin 1) :=
  Fam.Hom.index_ofCopies (fun _ => (0 : Fin 1)) (fun _ : Fin 1 => e.1)
    (fun _ => injective_markedForget_map e.1) (fun i i' h => absurd (Subsingleton.elim i i') h) j

theorem slot_coveredSingle_map (e : M ⟶ N) {j l : Fin 1}
    (h : Fam.Hom.index (coveredSingle.map e).1 j = some l) :
    slot (coveredSingle.map e).1 h = e.1 := by
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact slot_eq _ h rfl

theorem index_comp_coveredSingle (c : D ⟶ coveredSingle.obj M) (e : M ⟶ N) (i : Fin D.fam.1) :
    Fam.Hom.index (c ≫ coveredSingle.map e).1 i = Fam.Hom.index c.1 i :=
  (Fam.Hom.index_comp c.1 (coveredSingle.map e).1 i).trans (by
    rcases Fam.Hom.index c.1 i with _ | j
    · rfl
    · exact (index_coveredSingle_map e j).trans
        (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))

theorem slot_comp_coveredSingle (c : D ⟶ coveredSingle.obj M) (e : M ⟶ N) {i : Fin D.fam.1}
    (h : Fam.Hom.index c.1 i = some (0 : Fin 1))
    (h' : Fam.Hom.index (c ≫ coveredSingle.map e).1 i = some (0 : Fin 1)) :
    slot (c ≫ coveredSingle.map e).1 h' = slot c.1 h ≫ e.1 :=
  (slot_comp c.1 (coveredSingle.map e).1 h (index_coveredSingle_map e 0) h').trans
    (congrArg (slot c.1 h ≫ ·) (slot_coveredSingle_map e _))

theorem coveredSingle_map_injective {e e' : M ⟶ N}
    (h : coveredSingle.map e = coveredSingle.map e') : e = e' :=
  Subtype.ext ((slot_coveredSingle_map e (index_coveredSingle_map e 0)).symm.trans
    ((slot_congr (congrArg Subtype.val h) (index_coveredSingle_map e 0)
      (index_coveredSingle_map e' 0)).trans (slot_coveredSingle_map e' _)))

theorem mono_coveredSingle_map (e : M ⟶ N) : Mono (coveredSingle.map e) := by
  refine ⟨fun {Z} a b h => FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (index_comp_coveredSingle a e i).symm.trans ((congrArg (fun F => Fam.Hom.index F.1 i) h).trans
      (index_comp_coveredSingle b e i))) fun i j ha hb => ?_)⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have h₁ := (index_comp_coveredSingle a e i).trans ha
  have h₂ := (index_comp_coveredSingle b e i).trans hb
  have key := ((slot_comp_coveredSingle a e ha h₁).symm.trans
    (slot_congr (congrArg Subtype.val h) h₁ h₂)).trans (slot_comp_coveredSingle b e hb h₂)
  exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => Hom.injective e.1.1
    (congrArg (fun f : Z.fam.2 i ⟶ N.marked => Hom.toContinuousMap f.1 x) key)))

/-- A morphism of one-member families over a one-member family is one of marked surfaces. -/
theorem exists_eq_coveredSingle_map {K K' : CoveredSurface.{w + 1}} (e : K ⟶ M) (e' : K' ⟶ M)
    (a : coveredSingle.obj K ⟶ coveredSingle.obj K')
    (w : a ≫ coveredSingle.map e' = coveredSingle.map e) :
    ∃ q : K ⟶ K', coveredSingle.map q = a := by
  have h : Fam.Hom.index a.1 (0 : Fin 1) = some (0 : Fin 1) :=
    (index_comp_coveredSingle a e' (0 : Fin 1)).symm.trans
      ((congrArg (fun F => Fam.Hom.index F.1 (0 : Fin 1)) w).trans (index_coveredSingle_map e 0))
  refine ⟨⟨slot a.1 h, fun q hq => ?_⟩, FamClass.wide_ext (hom_ext_slots (funext (β := fun _ =>
    Option (Fin 1)) fun i => ?_) fun i j hF hG => ?_)⟩
  · obtain ⟨i, f, hf, hx⟩ := a.2 (0 : Fin 1) q hq
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rwa [slot_eq a.1 h hf]
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (index_coveredSingle_map _ _).trans h.symm
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (slot_coveredSingle_map _ hF)

/-- The kept members of a morphism to a one-member family. -/
abbrev keptMap (c : D ⟶ coveredSingle.obj M) (i : {i // Fam.Hom.index c.1 i = some (0 : Fin 1)}) :
    (D.fam.2 i.1).surface ⟶ M.marked.surface :=
  (slot c.1 i.2).1

/-- Maps glue through a morphism whose kept members cover. -/
theorem isUnionMap_of_isCover {c : D ⟶ coveredSingle.obj M} (hc : IsCover (keptMap c)) :
    DiskFunctor.IsUnionMap coveredSingle c where
  cancel {N a b} h := CoveredSurface.hom_ext (hc.hom_ext fun i => by
    have h₁ := (index_comp_coveredSingle c a i.1).trans i.2
    have h₂ := (index_comp_coveredSingle c b i.1).trans i.2
    exact congrArg Subtype.val ((slot_comp_coveredSingle c a i.2 h₁).symm.trans
      ((slot_congr (congrArg Subtype.val h) h₁ h₂).trans (slot_comp_coveredSingle c b i.2 h₂))))
  glue {N T} _ _ φ := fun ⟨t₀, N', h, g, hg⟩ => by
    have hval : Continuous fun t => (φ t).1 := continuous_induced_dom.comp φ.continuous
    have hloc := (Fam.isLocallyConstant_hom_index D.fam (coveredSingle.obj N).fam).comp_continuous
      hval
    have hidx : ∀ t, Fam.Hom.index (φ t).1 = Fam.Hom.index c.1 := fun t =>
      (hloc.apply_eq_of_preconnectedSpace t t₀).trans (funext fun i =>
        (index_comp_coveredSingle (φ t₀) h i).symm.trans
          ((congrArg (fun F => Fam.Hom.index F.1 i) hg.symm).trans
            (index_comp_coveredSingle c g i)))
    have hi : ∀ t (i : {i // Fam.Hom.index c.1 i = some (0 : Fin 1)}),
        Fam.Hom.index (φ t).1 i.1 = some (0 : Fin 1) := fun t i =>
      (congrFun (hidx t) i.1).trans i.2
    choose ψ hψ using fun t => hc.exists_glue (fun i => (slot (φ t).1 (hi t i)).1)
      fun i i' hne => disjoint_slot (φ t).1 (fun e => hne (Subtype.ext e)) (hi t i) (hi t i')
    have hval' : ∀ t i x, Hom.toContinuousMap (ψ t) (Hom.toContinuousMap (keptMap c i) x) =
        Hom.toContinuousMap (slot (φ t).1 (hi t i)).1 x := fun t i x =>
      congrArg (fun f => Hom.toContinuousMap f x) (hψ t i)
    have hmk : ∀ t y, y ∈ M.marked.marks ↔ Hom.toContinuousMap (ψ t) y ∈ N.marked.marks :=
      fun t y => by
        obtain ⟨i, x, rfl⟩ := hc.exists_eq y
        rw [hval']
        exact ((slot c.1 i.2).2 x).trans ((slot (φ t).1 (hi t i)).2 x).symm
    have hcov : ∀ t q, q ∈ N.marked.marks → q ∈ range (Hom.toContinuousMap (ψ t)) :=
      fun t q hq => by
        obtain ⟨i, f, hf, x, hx⟩ := (φ t).2 (0 : Fin 1) q hq
        have h₀ : Fam.Hom.index c.1 i = some (0 : Fin 1) :=
          (congrFun (hidx t) i).symm.trans (Fam.Hom.index_of_eq_inr _ hf)
        refine ⟨Hom.toContinuousMap (keptMap c ⟨i, h₀⟩) x, (hval' t ⟨i, h₀⟩ x).trans ?_⟩
        rw [slot_eq (φ t).1 (hi t ⟨i, h₀⟩) hf]
        exact hx
    let Ψ (t : T) : M ⟶ N :=
      ⟨⟨ψ t, fun y => (hmk t y).symm⟩, fun q hq => hcov t q hq⟩
    refine ⟨⟨Ψ, (CoveredSurface.isInducing_toSurfaceHom M N).continuous_iff.2
      (hc.continuous_of_comp ψ fun i => ?_)⟩, fun t => FamClass.wide_ext (hom_ext_slots
        (funext fun i => (index_comp_coveredSingle c (Ψ t) i).trans (congrFun (hidx t) i).symm)
        fun i j hF hG => ?_)⟩
    · exact ((isInducing_markedVal _ _).continuous.comp
        (continuous_slot hval fun t => hi t i)).congr fun t => (hψ t i).symm
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hk : Fam.Hom.index c.1 i = some (0 : Fin 1) := (congrFun (hidx t) i).symm.trans hG
      exact (slot_comp_coveredSingle c (Ψ t) hk hF).trans (Subtype.ext (hψ t ⟨i, hk⟩))

/-- A family over a marked surface maps onto the union of the images of its members. -/
theorem exists_markedUnionHom (f : D ⟶ coveredSingle.obj M) :
    ∃ (U : Opens M.marked.surface) (hU : ∀ q ∈ M.marked.marks, q ∈ U)
      (c : D ⟶ coveredSingle.obj (restrictMarked M U)),
      (U : Set M.marked.surface) = ⋃ i, range (Hom.toContinuousMap (keptMap f i)) ∧
        IsCover (keptMap c) ∧ c ≫ coveredSingle.map (inclMarked M U hU) = f := by
  have hone : ∀ (i : Fin D.fam.1) (j : Fin 1), Fam.Hom.index f.1 i = some j →
      Fam.Hom.index f.1 i = some (0 : Fin 1) :=
    fun i j h => h.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
  let U : Opens M.marked.surface :=
    ⟨⋃ i : {i // Fam.Hom.index f.1 i = some (0 : Fin 1)}, range (Hom.toContinuousMap (keptMap f i)),
      isOpen_iUnion fun i => (Hom.isOpenEmbedding (keptMap f i)).isOpen_range⟩
  have hU : ∀ q ∈ M.marked.marks, q ∈ U := fun q hq => by
    obtain ⟨i, g, hg, hx⟩ := f.2 (0 : Fin 1) q hq
    have hi := Fam.Hom.index_of_eq_inr f.1 hg
    obtain rfl := slot_eq f.1 hi hg
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  have hsub : ∀ i j (h : Fam.Hom.index f.1 i = some j),
      range (Hom.toContinuousMap (slot f.1 (hone i j h)).1) ⊆
        range (Hom.toContinuousMap (restrictMarkedHom M U).1) := fun i j h => by
    exact Subset.trans (fun x hx => mem_iUnion.2 ⟨⟨i, hone i j h⟩, hx⟩)
      (range_restrictMarkedHom M U).symm.subset
  choose l hl using fun i j h => exists_markedFactor _ _ (hsub i j h)
  have hval : ∀ i j h x, (MarkedPointSurface.forget.map (l i j h) x).1 =
      MarkedPointSurface.forget.map (slot f.1 (hone i j h)) x := fun i j h x =>
    congrArg (fun g : D.fam.2 i ⟶ M.marked => Hom.toContinuousMap g.1 x) (hl i j h)
  obtain ⟨A, hA, hs⟩ := exists_hom_of_slots (X := D.fam)
    (Y := (coveredSingle.obj (restrictMarked M U)).fam)
    (Fam.Hom.index (X := D.fam) (Y := (coveredSingle.obj M).fam) f.1) (fun i j h => l i j h)
    (fun i j h => injective_markedForget_map _) (fun i i' hne j h h' => disjoint_left.2 <| by
      rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
      exact disjoint_left.1 (disjoint_slot f.1 hne (hone i j h) (hone i' j h')) ⟨x, rfl⟩
        ⟨x', ((hval i' j h' x').symm.trans (congrArg Subtype.val hx')).trans (hval i j h x)⟩)
  have hcov : MarkedPointSurface.CoversMarks A := fun j q hq => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨i, g, hg, x, hx⟩ := f.2 (0 : Fin 1) q.1 ((mem_marks_restrictMarked _ _ q).1 hq)
    have hi := Fam.Hom.index_of_eq_inr f.1 hg
    obtain rfl := slot_eq f.1 hi hg
    refine ⟨i, _, slot_spec A ((congrFun hA i).trans hi), x, ?_⟩
    rw [hs i (0 : Fin 1) hi]
    exact Subtype.ext ((hval i (0 : Fin 1) hi x).trans hx)
  let c : D ⟶ coveredSingle.obj (restrictMarked M U) := ⟨A, hcov⟩
  have hkept : ∀ i : {i // Fam.Hom.index c.1 i = some (0 : Fin 1)},
      ∃ h : Fam.Hom.index f.1 i.1 = some (0 : Fin 1), ∀ x,
        (Hom.toContinuousMap (keptMap c i) x).1 =
          Hom.toContinuousMap (slot f.1 h).1 x := fun i => by
    have h₀ : Fam.Hom.index f.1 i.1 = some (0 : Fin 1) := (congrFun hA i.1).symm.trans i.2
    refine ⟨h₀, fun x => ?_⟩
    have := hs i.1 (0 : Fin 1) h₀ i.2
    change ((MarkedPointSurface.forget.map (slot A i.2)) x).1 = _
    rw [this]
    exact hval i.1 (0 : Fin 1) h₀ x
  refine ⟨U, hU, c, rfl, ⟨fun i i' hne => disjoint_left.2 ?_, fun y => ?_⟩,
    FamClass.wide_ext (hom_ext_slots (funext fun i =>
      (index_comp_coveredSingle c (inclMarked M U hU) i).trans (congrFun hA i))
      fun i j hF hG => ?_)⟩
  · rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    obtain ⟨h, hh⟩ := hkept i
    obtain ⟨h', hh'⟩ := hkept i'
    exact disjoint_left.1 (disjoint_slot f.1 (fun e => hne (Subtype.ext e)) h h') ⟨x, rfl⟩
      ⟨x', (hh' x').symm.trans ((congrArg Subtype.val hx').trans (hh x))⟩
  · obtain ⟨i, x, hx⟩ := mem_iUnion.1 y.2
    have hi : Fam.Hom.index c.1 i.1 = some (0 : Fin 1) := (congrFun hA i.1).trans i.2
    exact ⟨⟨i.1, hi⟩, x, Subtype.ext (((hkept ⟨i.1, hi⟩).choose_spec x).trans hx)⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hk : Fam.Hom.index c.1 i = some (0 : Fin 1) := (congrFun hA i).trans hG
    refine (slot_comp_coveredSingle c (inclMarked M U hU) hk hF).trans ?_
    exact (congrArg (· ≫ _) (hs i (0 : Fin 1) hG hk)).trans (hl i (0 : Fin 1) hG)

/-- The families of marked discs over a marked surface have unions. -/
theorem markedUnionSystem (M : CoveredSurface.{w + 1}) :
    DiskFunctor.UnionSystem coveredSingle M IsMarkedDiscs
      (coveringClass.{w + 1}.HasMembers MarkedPointSurface.IsDiskUnion) where
  mono _ e := mono_coveredSingle_map e
  injective := coveredSingle_map_injective
  exists_map _ _ e e' a w := exists_eq_coveredSingle_map e e' a w
  exists_union D f := by
    obtain ⟨U, hU, c, hrange, hc, hw⟩ := exists_markedUnionHom f
    have hK : IsMarkedDiscs (restrictMarked M U) := isDiskUnion_restrictMarked_iUnion
      (D := fun i : {i // Fam.Hom.index f.1 i = some (0 : Fin 1)} => D.1.fam.2 i.1)
      (fun i => D.2 i.1) (Y := M) (fun i => slot f.1 i.2)
      (fun i i' hne => disjoint_slot f.1 (fun h => hne (Subtype.ext h)) i.2 i'.2) U hrange
    exact ⟨⟨restrictMarked M U, hK⟩, inclMarked M U hU, c, isUnionMap_of_isCover hc, hw⟩

end FactorizationHomology.Bridge

end
