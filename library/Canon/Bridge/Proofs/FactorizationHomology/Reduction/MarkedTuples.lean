/-
Tuples of open unions of marked discs as representatives of families of marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFamilyShrink
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingles

/-!
# Families of marked discs over a family

The images of the members of a family of marked discs that a covering morphism sends to one
member form one union of marked discs.  So the tuples of such unions, one in each member, are
representatives of the families of marked discs over a family.

* `FactorizationHomology.Bridge.isDiskUnion_restrictMarked_iUnion`: the union of the images.
* `FactorizationHomology.Bridge.markedTupleRepresentatives`: the representatives.
* `FactorizationHomology.Bridge.markedTuples_le_iff`: their order is that of the maps over the
  family.
-/

universe u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge



/-- The inclusion of an open subset with its marks. -/
def restrictMarkedHom (X : CoveredSurface.{u}) (U : Opens X.marked.surface) :
    (restrictMarked X U).marked ⟶ X.marked :=
  ⟨X.marked.surface.ofRestrict U, fun p => (mem_marks_restrictMarked X U p).symm⟩

theorem range_restrictMarkedHom (X : CoveredSurface.{u}) (U : Opens X.marked.surface) :
    range (Surface.Hom.toContinuousMap (restrictMarkedHom X U).1) = (U : Set X.marked.surface) :=
  range_ofRestrict U

/-- The union of the images of disjointly embedded marked discs is one of marked discs. -/
theorem isDiskUnion_restrictMarked_iUnion {ι : Type*} [Finite ι]
    {D : ι → MarkedPointSurface.{u}} (hD : ∀ i, (D i).IsDiskUnion) {Y : CoveredSurface.{u}}
    (g : ∀ i, D i ⟶ Y.marked)
    (hdisj : Pairwise fun i i' => Disjoint (range (Surface.Hom.toContinuousMap (g i).1))
      (range (Surface.Hom.toContinuousMap (g i').1)))
    (U : Opens Y.marked.surface)
    (hU : (U : Set Y.marked.surface) = ⋃ i, range (Surface.Hom.toContinuousMap (g i).1)) :
    (restrictMarked Y U).marked.IsDiskUnion := by
  have : Fintype ι := Fintype.ofFinite ι
  choose k P φ hP hφd hφc using hD
  have hsub : ∀ i a, range (Surface.Hom.toContinuousMap (φ i a ≫ g i).1) ⊆
      range (Surface.Hom.toContinuousMap (restrictMarkedHom Y U).1) := fun i a => by
    rintro _ ⟨x, rfl⟩
    rw [range_restrictMarkedHom, hU]
    exact mem_iUnion.2 ⟨i, _, rfl⟩
  choose ψ hψ using fun i a => exists_markedFactor _ _ (hsub i a)
  have hval : ∀ i a x, (MarkedPointSurface.forget.map (ψ i a) x).1 =
      MarkedPointSurface.forget.map (g i) (MarkedPointSurface.forget.map (φ i a) x) := fun i a x =>
    congrArg (fun f : P i a ⟶ Y.marked => Surface.Hom.toContinuousMap f.1 x) (hψ i a)
  let σ := (Fintype.equivFin (Σ i, Fin (k i))).symm
  refine ⟨_, fun n => P (σ n).1 (σ n).2, fun n => ψ (σ n).1 (σ n).2, fun n => hP _ _,
    fun n n' hn => disjoint_left.2 ?_, iUnion_eq_univ_iff.2 fun y => ?_⟩
  · rintro y ⟨x, rfl⟩ ⟨x', hx'⟩
    have key : ∀ s s' : Σ i, Fin (k i), s ≠ s' → ∀ x x',
        (MarkedPointSurface.forget.map (ψ s'.1 s'.2) x').1 ≠
          (MarkedPointSurface.forget.map (ψ s.1 s.2) x).1 := by
      rintro ⟨i, a⟩ ⟨i', a'⟩ hne x x' e
      rw [hval, hval] at e
      by_cases hi : i = i'
      · subst hi
        exact disjoint_left.1 (hφd i fun h => hne (congrArg (Sigma.mk i) h)) ⟨x, rfl⟩
          ⟨x', injective_markedForget_map (g i) e⟩
      · exact disjoint_left.1 (hdisj hi) ⟨_, rfl⟩ ⟨_, e⟩
    exact key _ _ (fun h => hn (σ.injective h)) x x' (congrArg Subtype.val hx')
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hU.subset y.2)
    obtain ⟨a, x, hx⟩ := mem_iUnion.1 ((hφc i).symm.subset (mem_univ z))
    obtain ⟨n, hn⟩ := σ.surjective ⟨i, a⟩
    refine ⟨n, ?_⟩
    suffices key : ∀ s : Σ i, Fin (k i), s = ⟨i, a⟩ →
        y ∈ range (MarkedPointSurface.forget.map (ψ s.1 s.2)) from key _ hn
    rintro _ rfl
    exact ⟨x, Subtype.ext ((hval i a x).trans ((congrArg _ hx).trans hz))⟩

section Tuples

variable {X : coveringClass.{w + 1}.Wide} {M₀ : Fin X.fam.1 → Type w}
  [∀ j, TopologicalSpace (M₀ j)] (e : ∀ j, (X.fam.2 j).surface ≃ₜ M₀ j)

/-- A union of marked discs in every member of a family. -/
abbrev MarkedTuples : Type w :=
  ∀ j, MarkedDiscs (X := ⟨X.fam.2 j⟩) (e j)

variable {e}

/-- The family of these unions. -/
abbrev tupleObj (t : MarkedTuples e) :
    coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion :=
  ⟨⟨⟨X.fam.1, fun j => (restrictMarked ⟨X.fam.2 j⟩ (pullOpens (e j) (t j).1)).marked⟩⟩,
    fun j => (t j).2.2⟩

theorem exists_tupleIncl (t : MarkedTuples e) :
    ∃ F : (tupleObj t).1 ⟶ X, Fam.Hom.index F.1 = some ∧
      ∀ j (h : Fam.Hom.index F.1 j = some j),
        slot F.1 h = restrictMarkedHom ⟨X.fam.2 j⟩ (pullOpens (e j) (t j).1) := by
  obtain ⟨F, hF, hs⟩ := exists_hom_of_slots (X := (tupleObj t).1.fam) (Y := X.fam) some
    (fun i j h => restrictMarkedHom ⟨X.fam.2 i⟩ (pullOpens (e i) (t i).1) ≫
      eqToHom (congrArg X.fam.2 (Option.some_injective _ h)))
    (fun i j h => injective_markedForget_map _) (fun i i' hne j h h' =>
      absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne)
  have hs' : ∀ j (h : Fam.Hom.index F j = some j),
      slot F h = restrictMarkedHom ⟨X.fam.2 j⟩ (pullOpens (e j) (t j).1) := fun j h =>
    (hs j j rfl h).trans (Category.comp_id _)
  refine ⟨⟨F, fun j q hq => ⟨j, _, slot_spec F (congrFun hF j), ?_⟩⟩, hF, hs'⟩
  rw [hs' j]
  exact ⟨⟨q, (t j).2.1 q hq⟩, rfl⟩

/-- The inclusion of the unions in the family. -/
def tupleIncl (t : MarkedTuples e) : (tupleObj t).1 ⟶ X :=
  (exists_tupleIncl t).choose

theorem index_tupleIncl (t : MarkedTuples e) : Fam.Hom.index (tupleIncl t).1 = some :=
  (exists_tupleIncl t).choose_spec.1

theorem slot_tupleIncl (t : MarkedTuples e) (j : Fin X.fam.1)
    (h : Fam.Hom.index (tupleIncl t).1 j = some j) :
    slot (tupleIncl t).1 h = restrictMarkedHom ⟨X.fam.2 j⟩ (pullOpens (e j) (t j).1) :=
  (exists_tupleIncl t).choose_spec.2 j h

theorem index_comp_tupleIncl {D : coveringClass.{w + 1}.Wide} {t : MarkedTuples e}
    (a : D ⟶ (tupleObj t).1) (i : Fin D.fam.1) :
    Fam.Hom.index (a ≫ tupleIncl t).1 i = Fam.Hom.index a.1 i := by
  refine (Fam.Hom.index_comp a.1 (tupleIncl t).1 i).trans ?_
  rcases Fam.Hom.index a.1 i with _ | j
  · rfl
  · exact congrFun (index_tupleIncl t) j

theorem mono_tupleIncl (t : MarkedTuples e) : Mono (tupleIncl t) := by
  refine ⟨fun {Z} a b h => FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (index_comp_tupleIncl a i).symm.trans ((congrArg (fun F => Fam.Hom.index F.1 i) h).trans
      (index_comp_tupleIncl b i))) fun i j ha hb => ?_)⟩
  have hj := congrFun (index_tupleIncl t) j
  have h₁ : Fam.Hom.index (a.1 ≫ (tupleIncl t).1) i = some j :=
    (index_comp_tupleIncl a i).trans ha
  have h₂ : Fam.Hom.index (b.1 ≫ (tupleIncl t).1) i = some j :=
    (index_comp_tupleIncl b i).trans hb
  have key := ((slot_comp a.1 (tupleIncl t).1 ha hj h₁).symm.trans
    (slot_congr (congrArg Subtype.val h) h₁ h₂)).trans (slot_comp b.1 (tupleIncl t).1 hb hj h₂)
  rw [slot_tupleIncl] at key
  exact Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => Subtype.ext (congrArg
    (fun f : Z.fam.2 i ⟶ X.fam.2 j => Surface.Hom.toContinuousMap f.1 x) key)))

/-- A larger tuple receives a smaller one over the family. -/
theorem exists_tupleHom {t t' : MarkedTuples e} (h : t ≤ t') :
    ∃ p : (tupleObj t).1 ⟶ (tupleObj t').1, p ≫ tupleIncl t' = tupleIncl t := by
  choose p hp using fun j => CoveredSurface.exists_factor
    (inclMarked ⟨X.fam.2 j⟩ _ (t' j).2.1) (inclMarked ⟨X.fam.2 j⟩ _ (t j).2.1)
    ((range_inclMarked _ _ (t j).2.1).subset.trans
      ((preimage_mono (f := e j) (h j)).trans (range_inclMarked _ _ (t' j).2.1).symm.subset))
  obtain ⟨P, hP, hs⟩ := exists_hom_of_slots (X := (tupleObj t).1.fam) (Y := (tupleObj t').1.fam)
    some (fun i j hij => (p i).1 ≫ eqToHom (congrArg (tupleObj t').1.fam.2
      (Option.some_injective _ hij)))
    (fun i j hij => injective_markedForget_map _) (fun i i' hne j hi hi' =>
      absurd ((Option.some_injective _ hi).trans (Option.some_injective _ hi').symm) hne)
  have hc : MarkedPointSurface.CoversMarks P := fun j q hq => by
    refine ⟨j, _, slot_spec P (congrFun hP j), ?_⟩
    rw [(hs j j rfl (congrFun hP j)).trans (Category.comp_id _)]
    exact (p j).2 q hq
  refine ⟨⟨P, hc⟩, FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (index_comp_tupleIncl (D := (tupleObj t).1) ⟨P, hc⟩ i).trans ((congrFun hP i).trans
      (congrFun (index_tupleIncl t) i).symm)) fun i j hF hG => ?_)⟩
  obtain rfl : i = j := Option.some_injective _ ((congrFun (index_tupleIncl t) i).symm.trans hG)
  refine (slot_comp P (tupleIncl t').1 (congrFun hP i) (congrFun (index_tupleIncl t') i) hF).trans ?_
  rw [(hs i i rfl (congrFun hP i)).trans (Category.comp_id _), slot_tupleIncl, slot_tupleIncl]
  exact congrArg Subtype.val (hp i)

/-- The tuples are ordered by the maps over the family. -/
theorem markedTuples_le_iff (t t' : MarkedTuples e) :
    t ≤ t' ↔ ∃ a : (tupleObj t).1 ⟶ (tupleObj t').1, a ≫ tupleIncl t' = tupleIncl t := by
  refine ⟨exists_tupleHom, fun ⟨a, ha⟩ j => ?_⟩
  refine ((e j).surjective.preimage_subset_preimage_iff).1 fun x hx => ?_
  have ha' : Fam.Hom.index a.1 j = some j := (index_comp_tupleIncl a j).symm.trans
    ((congrArg (fun F : (tupleObj t).1 ⟶ X => Fam.Hom.index F.1 j) ha).trans
      (congrFun (index_tupleIncl t) j))
  have hi := congrFun (index_tupleIncl t') j
  have h₁ : Fam.Hom.index (a.1 ≫ (tupleIncl t').1) j = some j :=
    (index_comp_tupleIncl a j).trans ha'
  have key := ((slot_comp a.1 (tupleIncl t').1 ha' hi h₁).symm.trans
    (slot_congr (congrArg Subtype.val ha) h₁ (congrFun (index_tupleIncl t) j)))
  rw [slot_tupleIncl, slot_tupleIncl] at key
  have hx' := congrArg (fun f : (tupleObj t).1.fam.2 j ⟶ X.fam.2 j =>
    Surface.Hom.toContinuousMap f.1 ⟨x, hx⟩) key
  exact mem_of_eq_of_mem hx'.symm (Surface.Hom.toContinuousMap (slot a.1 ha').1 ⟨x, hx⟩).2

variable {D D' : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion}

/-- The union of the images in one member of a morphism of families. -/
def fibreImage (f : D.1 ⟶ X) (j : Fin X.fam.1) : Opens (X.fam.2 j).surface :=
  ⟨⋃ i : {i // Fam.Hom.index f.1 i = some j},
      range (Surface.Hom.toContinuousMap (slot f.1 i.2).1),
    isOpen_iUnion fun i => (Surface.Hom.isOpenEmbedding (slot f.1 i.2).1).isOpen_range⟩

variable (e) in
/-- The tuple of the images of a covering morphism from marked discs. -/
def tupleOfHom (f : D.1 ⟶ X) : MarkedTuples e := fun j =>
  ⟨⟨e j '' fibreImage f j, (e j).isOpenMap _ (fibreImage f j).isOpen⟩, by
    have h : pullOpens (e j) ⟨e j '' fibreImage f j, (e j).isOpenMap _ (fibreImage f j).isOpen⟩ =
        fibreImage f j := Opens.ext ((e j).injective.preimage_image _)
    rw [h]
    refine ⟨fun q hq => ?_, isDiskUnion_restrictMarked_iUnion
      (D := fun i : {i // Fam.Hom.index f.1 i = some j} => D.1.fam.2 i.1) (fun i => D.2 i.1)
      (Y := ⟨X.fam.2 j⟩) (fun i => slot f.1 i.2)
      (fun i i' hne => disjoint_slot f.1 (fun h => hne (Subtype.ext h)) i.2 i'.2) _ rfl⟩
    obtain ⟨i, g, hg, hx⟩ := f.2 j q hq
    have hi := Fam.Hom.index_of_eq_inr f.1 hg
    obtain rfl := slot_eq f.1 hi hg
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩⟩

theorem pullOpens_tupleOfHom (f : D.1 ⟶ X) (j : Fin X.fam.1) :
    pullOpens (e j) (tupleOfHom e f j).1 = fibreImage f j :=
  Opens.ext ((e j).injective.preimage_image _)

/-- A morphism from marked discs maps to the tuple of its images. -/
theorem exists_toTuple (f : D.1 ⟶ X) :
    ∃ a : D.1 ⟶ (tupleObj (tupleOfHom e f)).1, a ≫ tupleIncl (tupleOfHom e f) = f := by
  have hsub : ∀ i j (h : Fam.Hom.index f.1 i = some j),
      range (Surface.Hom.toContinuousMap (slot f.1 h).1) ⊆ range (Surface.Hom.toContinuousMap
        (restrictMarkedHom ⟨X.fam.2 j⟩ (pullOpens (e j) (tupleOfHom e f j).1)).1) := fun i j h => by
    rw [range_restrictMarkedHom, pullOpens_tupleOfHom]
    exact fun x hx => mem_iUnion.2 ⟨⟨i, h⟩, hx⟩
  choose l hl using fun i j h => exists_markedFactor _ _ (hsub i j h)
  have hval : ∀ i j h x, (MarkedPointSurface.forget.map (l i j h) x).1 =
      MarkedPointSurface.forget.map (slot f.1 h) x := fun i j h x =>
    congrArg (fun g : D.1.fam.2 i ⟶ X.fam.2 j => Surface.Hom.toContinuousMap g.1 x) (hl i j h)
  obtain ⟨A, hA, hs⟩ := exists_hom_of_slots (X := D.1.fam)
    (Y := (tupleObj (tupleOfHom e f)).1.fam) (Fam.Hom.index (X := D.1.fam) (Y := X.fam) f.1) l
    (fun i j h => injective_markedForget_map _) (fun i i' hne j h h' => disjoint_left.2 <| by
      rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
      exact disjoint_left.1 (disjoint_slot f.1 hne h h') ⟨x, rfl⟩
        ⟨x', ((hval i' j h' x').symm.trans (congrArg Subtype.val hx')).trans (hval i j h x)⟩)
  have hcov : MarkedPointSurface.CoversMarks A := fun j q hq => by
    obtain ⟨i, g, hg, x, hx⟩ := f.2 j q.1 ((mem_marks_restrictMarked _ _ q).1 hq)
    have hi := Fam.Hom.index_of_eq_inr f.1 hg
    obtain rfl := slot_eq f.1 hi hg
    refine ⟨i, _, slot_spec A ((congrFun hA i).trans hi), x, ?_⟩
    rw [hs i j hi]
    exact Subtype.ext ((hval i j hi x).trans hx)
  refine ⟨⟨A, hcov⟩, FamClass.wide_ext (hom_ext_slots (funext fun i =>
    (index_comp_tupleIncl (D := D.1) ⟨A, hcov⟩ i).trans (congrFun hA i)) fun i j hF hG => ?_)⟩
  have hAi : Fam.Hom.index A i = some j := (congrFun hA i).trans hG
  refine (slot_comp A (tupleIncl _).1 hAi (congrFun (index_tupleIncl _) j) hF).trans ?_
  rw [hs i j hG, slot_tupleIncl]
  exact hl i j hG

/-- Factorisations give inequalities of tuples. -/
theorem tupleOfHom_le (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ X) (f : D.1 ⟶ X) (w : a ≫ f' = f) :
    tupleOfHom e f ≤ tupleOfHom e f' := fun j => image_mono <| iUnion_subset fun i => by
  rintro _ ⟨x, rfl⟩
  have h : Fam.Hom.index (a.1 ≫ f'.1) i.1 = some j :=
    (congrArg (fun F : D.1 ⟶ X => Fam.Hom.index F.1 i.1) w).trans i.2
  obtain ⟨l, hl, hl'⟩ : ∃ l, Fam.Hom.index a.1 i.1 = some l ∧ Fam.Hom.index f'.1 l = some j := by
    have h' := (Fam.Hom.index_comp a.1 f'.1 i.1).symm.trans h
    rcases hl : Fam.Hom.index a.1 i.1 with _ | l
    · simp [hl] at h'
    · exact ⟨l, rfl, by simpa [hl] using h'⟩
  refine mem_iUnion.2 ⟨⟨l, hl'⟩, Surface.Hom.toContinuousMap (slot a.1 hl).1 x, ?_⟩
  exact congrArg (fun g => Surface.Hom.toContinuousMap g.1 x)
    ((slot_comp a.1 f'.1 hl hl' h).symm.trans (slot_congr (congrArg Subtype.val w) h i.2))

variable (e) in
/-- The tuples are representatives of the families of marked discs over the family. -/
def markedTupleRepresentatives :
    DiskFunctor.Representatives (coveringClass.{w + 1}.HasMembers MarkedPointSurface.IsDiskUnion) X
      (MarkedTuples e) where
  obj := tupleObj
  incl := tupleIncl
  mono := mono_tupleIncl
  rep _ f := tupleOfHom e f
  toRep D f := (exists_toTuple (e := e) f).choose
  toRep_incl D f := (exists_toTuple (e := e) f).choose_spec
  exists_repHom {D D'} a f' f w := by
    obtain ⟨p, hp⟩ := exists_tupleHom (tupleOfHom_le (e := e) a f' f w)
    refine ⟨p, ?_, hp⟩
    have := mono_tupleIncl (tupleOfHom e f')
    rw [← cancel_mono (tupleIncl (tupleOfHom e f')), Category.assoc, Category.assoc, hp,
      (exists_toTuple (e := e) f).choose_spec, (exists_toTuple (e := e) f').choose_spec, w]

end Tuples

end FactorizationHomology.Bridge

end
