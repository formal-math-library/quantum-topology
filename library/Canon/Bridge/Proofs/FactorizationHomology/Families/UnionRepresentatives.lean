/-
Unions of smooth discs in the parts of a covered surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Interpret
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlaneLifts
import Canon.Bridge.Proofs.FactorizationHomology.Families.RefinedRepresentatives

/-!
# Representatives over a covered surface

A union of planes in a surface covered by disjoint parts is the union of its unions of planes in
the parts.  So the unions of tuples of smooth discs of small parts represent the families of
unions of planes over the surface, and refine the tuples.

* `IsCover.exists_pieces`: a union of planes cut along the parts.
* `FamPseudo.unionReps`, `FamPseudo.unionRefinement`: the representatives and the refinement.
-/

open CategoryTheory Set InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open OperadicNerve Surface

namespace IsCover

variable {ι : Type*} {D : ι → Surface.{w + 1} false} {U : Surface.{w + 1} false}
  {c : ∀ i, D i ⟶ U}

theorem isClopen_range (h : IsCover c) (i : ι) :
    IsClopen (range (Hom.toContinuousMap (c i))) := by
  refine ⟨⟨?_⟩, (Hom.isOpenEmbedding (c i)).isOpen_range⟩
  have h' : (range (Hom.toContinuousMap (c i)))ᶜ =
      ⋃ j ∈ ({i}ᶜ : Set ι), range (Hom.toContinuousMap (c j)) := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · intro hy
      obtain ⟨j, x, rfl⟩ := h.exists_eq y
      exact ⟨j, fun hj => hy (hj ▸ mem_range_self x), mem_range_self x⟩
    · rintro ⟨j, hj, hy⟩ hy'
      exact disjoint_left.1 (h.disjoint hj) hy hy'
  rw [h']
  exact isOpen_biUnion fun j _ => (Hom.isOpenEmbedding _).isOpen_range

/-- The part of a union of planes in each part of a covered surface is a union of planes. -/
theorem exists_pieces (h : IsCover c) {K : Surface.{w + 1} false} (hK : K.IsDiskUnion false)
    (e : K ⟶ U) (i : ι) :
    ∃ (P : DiskSurf.{w}) (g : P.1 ⟶ D i), range (Hom.toContinuousMap (g ≫ c i)) =
      range (Hom.toContinuousMap e) ∩ range (Hom.toContinuousMap (c i)) := by
  classical
  obtain ⟨d⟩ := nonempty_diskCover hK
  let ι₀ := {a : Fin d.card //
    range (Hom.toContinuousMap (d.emb a ≫ e)) ⊆ range (Hom.toContinuousMap (c i))}
  choose g hg using fun a : ι₀ => Surface.exists_comp_eq_of_range_subset (c i) _ a.2
  have hdisj : ∀ a b : ι₀, a ≠ b →
      Disjoint (range (Hom.toContinuousMap (g a))) (range (Hom.toContinuousMap (g b))) := by
    intro a b hab
    refine disjoint_left.2 ?_
    rintro y ⟨p, rfl⟩ ⟨q, hq⟩
    have hp := congrArg (fun f => Hom.toContinuousMap f p) (hg a)
    have hq' := congrArg (fun f => Hom.toContinuousMap f q) (hg b)
    refine hab (Subtype.ext (d.eq_of_eq (p := p) (q := q) (Hom.injective e ?_)).1)
    exact hp.symm.trans ((congrArg (Hom.toContinuousMap (c i)) hq).symm.trans hq')
  obtain ⟨P, f, u, hP, hu, huf⟩ := exists_union (ι := ι₀) (D := fun _ => Surface.plane false)
    (fun _ => Disk2Op.isDiskUnion_plane) g fun a b hab => hdisj a b hab
  refine ⟨⟨P, hP⟩, f, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨?_, ⟨_, rfl⟩⟩
    obtain ⟨a, p, rfl⟩ := hu.exists_eq y
    exact ⟨Hom.toContinuousMap (d.emb a.1) p, (congrArg (fun φ => Hom.toContinuousMap φ p)
      (hg a)).symm.trans (congrArg (fun φ => Hom.toContinuousMap (φ ≫ c i) p) (huf a)).symm⟩
  · rintro _ ⟨⟨x, rfl⟩, hy⟩
    obtain ⟨a, p, rfl⟩ := d.exists_eq x
    have ha : range (Hom.toContinuousMap (d.emb a ≫ e)) ⊆ range (Hom.toContinuousMap (c i)) :=
      (DiskCover.isPreconnected_range_comp (Hom.toContinuousMap (d.emb a ≫ e)).continuous).subset_isClopen
        (h.isClopen_range i) ⟨_, mem_range_self p, hy⟩
    exact ⟨Hom.toContinuousMap (u ⟨a, ha⟩) p,
      (congrArg (fun φ => Hom.toContinuousMap (φ ≫ c i) p) (huf ⟨a, ha⟩)).trans
        (congrArg (fun φ => Hom.toContinuousMap φ p) (hg ⟨a, ha⟩))⟩

end IsCover

namespace FamPseudo

variable {U : Surface.{w + 1} false} {W : SurfFam.{w}} [∀ l, Small.{w} (W.2 l)]
  {Φ : W ⟶ surfSingle U} (hi : ∀ l, Fam.Hom.index Φ l = some (0 : Fin 1))
  (hc : IsCover fun l => slot Φ (hi l))

/-- The tuples of unions of smooth discs of the parts. -/
abbrev PartTuples (W : SurfFam.{w}) [∀ l, Small.{w} (W.2 l)] : Type w :=
  ∀ l, SmoothDiscs (smallCopy (W.2 l))

include hc in
theorem exists_unionTuple (j : PartTuples W) :
    ∃ (K : DiskSurf.{w}) (e : K.1 ⟶ U) (u : ((famReps W).obj j).1 ⟶ surfSingle K.1)
      (hu : ∀ l, Fam.Hom.index u l = some (0 : Fin 1)),
      (IsCover fun l => slot u (hu l)) ∧ u ≫ Mfld2Op.singleHom e = (famReps W).incl j ≫ Φ ∧
        range (Hom.toContinuousMap e) =
          ⋃ l, range (Hom.toContinuousMap ((discReps (W.2 l)).incl (j l) ≫ slot Φ (hi l))) := by
  let g (l : Fin W.1) : ((discReps (W.2 l)).obj (j l)).1 ⟶ U :=
    (discReps (W.2 l)).incl (j l) ≫ slot Φ (hi l)
  have hdisj : ∀ l l', l ≠ l' →
      Disjoint (range (Hom.toContinuousMap (g l))) (range (Hom.toContinuousMap (g l'))) :=
    fun l l' hne => by
      simp only [g, Hom.toContinuousMap_comp, ContinuousMap.coe_comp]
      exact (hc.disjoint hne).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  obtain ⟨K, e, c, hK, hcov, hce⟩ := exists_union (ι := Fin W.1)
    (fun l => ((discReps (W.2 l)).obj (j l)).2) g fun l l' hne => hdisj l l' hne
  obtain ⟨u, hu, hus⟩ := exists_hom_of_slots (X := ((famReps W).obj j).1) (Y := surfSingle K)
    (fun _ => some (0 : Fin 1)) (fun l _ _ => c l) (fun l _ _ => Surface.Hom.injective (c l))
    fun l l' hne _ _ _ => hcov.disjoint hne
  have hu' : ∀ l, Fam.Hom.index u l = some (0 : Fin 1) := congrFun hu
  have hslot : ∀ l, slot u (hu' l) = c l := fun l => hus l 0 rfl _
  refine ⟨⟨K, hK⟩, e, u, hu', ?_, ?_, Subset.antisymm ?_ ?_⟩
  · exact (funext hslot : (fun l => slot u (hu' l)) = c) ▸ hcov
  · have h₁ : ∀ l, Fam.Hom.index (u ≫ Mfld2Op.singleHom e) l = some (0 : Fin 1) := fun l =>
      (index_comp_singleHom u e l).trans (hu' l)
    have h₂ : ∀ l : Fin W.1, Fam.Hom.index ((famReps W).incl j ≫ Φ) l = some (0 : Fin 1) :=
      fun l => (Fam.Hom.index_comp ((famReps W).incl j) Φ l).trans
        ((congrArg (fun o => o.bind (Fam.Hom.index Φ))
          (congrFun (index_memberwise fun l => (discReps (W.2 l)).incl (j l)) l)).trans (hi l))
    refine hom_ext_slots (funext fun l => (h₁ l).trans (h₂ l).symm) fun l b hF hG => ?_
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ((slot_comp u _ (hu' l) (index_singleHom e 0) hF).trans ?_).trans
      (slot_comp ((famReps W).incl j) Φ
        (congrFun (index_memberwise fun l => (discReps (W.2 l)).incl (j l)) l) (hi l) hG).symm
    rw [slot_singleHom, hslot]
    exact (hce l).trans (congrArg (· ≫ slot Φ (hi l))
      (slot_memberwise (fun l => (discReps (W.2 l)).incl (j l)) l _).symm)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨l, x, rfl⟩ := hcov.exists_eq y
    exact mem_iUnion.2 ⟨l, x, congrArg (fun φ => Hom.toContinuousMap φ x) (hce l).symm⟩
  · rintro _ hy
    obtain ⟨l, x, rfl⟩ := mem_iUnion.1 hy
    exact ⟨Hom.toContinuousMap (c l) x, congrArg (fun φ => Hom.toContinuousMap φ x) (hce l)⟩

/-- The union of a tuple. -/
def unionObj (j : PartTuples W) : DiskSurf.{w} :=
  (exists_unionTuple hi hc j).choose

/-- The union of a tuple, in the surface. -/
def unionIncl (j : PartTuples W) : (unionObj hi hc j).1 ⟶ U :=
  (exists_unionTuple hi hc j).choose_spec.choose

/-- The morphism of a tuple to its union. -/
def unionHom (j : PartTuples W) : ((famReps W).obj j).1 ⟶ surfSingle (unionObj hi hc j).1 :=
  (exists_unionTuple hi hc j).choose_spec.choose_spec.choose

theorem index_unionHom (j : PartTuples W) (l : Fin W.1) :
    Fam.Hom.index (unionHom hi hc j) l = some (0 : Fin 1) :=
  (exists_unionTuple hi hc j).choose_spec.choose_spec.choose_spec.choose l

theorem isCover_unionHom (j : PartTuples W) :
    IsCover fun l => slot (unionHom hi hc j) (index_unionHom hi hc j l) :=
  (exists_unionTuple hi hc j).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem unionHom_incl (j : PartTuples W) :
    unionHom hi hc j ≫ Mfld2Op.singleHom (unionIncl hi hc j) = (famReps W).incl j ≫ Φ :=
  (exists_unionTuple hi hc j).choose_spec.choose_spec.choose_spec.choose_spec.2.1

theorem range_unionIncl (j : PartTuples W) : range (Hom.toContinuousMap (unionIncl hi hc j)) =
    ⋃ l, range (Hom.toContinuousMap ((discReps (W.2 l)).incl (j l) ≫ slot Φ (hi l))) :=
  (exists_unionTuple hi hc j).choose_spec.choose_spec.choose_spec.choose_spec.2.2

/-- Every union of planes in the surface has the image of the union of a tuple. -/
theorem exists_tuple_range (K : DiskSurf.{w}) (e : K.1 ⟶ U) : ∃ j : PartTuples W,
    range (Hom.toContinuousMap (unionIncl hi hc j)) = range (Hom.toContinuousMap e) := by
  choose P g hg using hc.exists_pieces K.2 e
  refine ⟨fun l => SmoothDiscs.ofHom (smallCopy (W.2 l)) (P l).2 (g l), ?_⟩
  have h : ∀ l, range (Hom.toContinuousMap ((discReps (W.2 l)).incl
      (SmoothDiscs.ofHom (smallCopy (W.2 l)) (P l).2 (g l)) ≫ slot Φ (hi l))) =
        range (Hom.toContinuousMap e) ∩ range (Hom.toContinuousMap (slot Φ (hi l))) := fun l => by
    refine Eq.trans ?_ (hg l)
    simp only [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp]
    refine congrArg _ ?_
    change range (Hom.toContinuousMap ((W.2 l).ofRestrict _)) = _
    rw [range_ofRestrict, SmoothDiscs.pullOpens_ofHom, coe_imageOpens]
  rw [range_unionIncl, iUnion_congr h, ← inter_iUnion]
  refine inter_eq_left.2 fun y _ => ?_
  obtain ⟨l, x, rfl⟩ := hc.exists_eq y
  exact mem_iUnion.2 ⟨l, x, rfl⟩

/-- The tuple with the same image as a union of planes. -/
def unionTupleOf (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle U) : PartTuples W :=
  (exists_tuple_range hi hc (unionFactor D f).1 (unionFactor D f).2).choose

theorem range_unionTupleOf (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle U) :
    range (Hom.toContinuousMap (unionIncl hi hc (unionTupleOf hi hc D f))) =
      range (Hom.toContinuousMap (unionFactor D f).2) :=
  (exists_tuple_range hi hc (unionFactor D f).1 (unionFactor D f).2).choose_spec

theorem exists_toUnionTuple (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle U) :
    ∃ t : D.1 ⟶ surfSingle (unionObj hi hc (unionTupleOf hi hc D f)).1,
      t ≫ Mfld2Op.singleHom (unionIncl hi hc (unionTupleOf hi hc D f)) = f := by
  obtain ⟨q, hq⟩ := Surface.exists_comp_eq_of_range_subset
    (unionIncl hi hc (unionTupleOf hi hc D f)) (unionFactor D f).2
    (range_unionTupleOf hi hc D f).symm.subset
  exact ⟨toUnion D f ≫ Mfld2Op.singleHom q, by
    rw [Category.assoc, ← singleHom_comp, hq, toUnion_comp]⟩

/-- The unions of tuples represent the families of unions of planes over the surface. -/
def unionReps : DiskFunctor.Representatives (HasMembers (Surface.IsDiskUnion false))
    (surfSingle U) (PartTuples W) where
  obj j := diskSingle (unionObj hi hc j)
  incl j := Mfld2Op.singleHom (unionIncl hi hc j)
  mono j := mono_singleHom _
  rep D f := unionTupleOf hi hc D f
  toRep D f := (exists_toUnionTuple hi hc D f).choose
  toRep_incl D f := (exists_toUnionTuple hi hc D f).choose_spec
  exists_repHom {D D'} a f' f w := by
    obtain ⟨q, -, hq⟩ := exists_unionHom a f' f w
    have hsub : range (Hom.toContinuousMap (unionIncl hi hc (unionTupleOf hi hc D f))) ⊆
        range (Hom.toContinuousMap (unionIncl hi hc (unionTupleOf hi hc D' f'))) := by
      rw [range_unionTupleOf, range_unionTupleOf, ← hq]
      simp only [Hom.toContinuousMap_comp, ContinuousMap.coe_comp]
      exact range_comp_subset_range _ _
    obtain ⟨p, hp⟩ := Surface.exists_comp_eq_of_range_subset _ _ hsub
    refine ⟨Mfld2Op.singleHom p, ?_, singleHom_comp_eq hp⟩
    have := mono_singleHom (unionIncl hi hc (unionTupleOf hi hc D' f'))
    rw [← cancel_mono (Mfld2Op.singleHom (unionIncl hi hc (unionTupleOf hi hc D' f'))),
      Category.assoc, singleHom_comp_eq hp, Category.assoc,
      (exists_toUnionTuple hi hc D f).choose_spec,
      (exists_toUnionTuple hi hc D' f').choose_spec, w]

/-- The unions of tuples refine the tuples. -/
def unionRefinement : DiskFunctor.Refinement (famReps W) (unionReps hi hc) Φ where
  hom j := unionHom hi hc j
  hom_incl j := unionHom_incl hi hc j
  exists_lift {i j} a w := by
    obtain ⟨q, -, hq⟩ := exists_eq_singleHom (e := unionIncl hi hc i) (e' := unionIncl hi hc j) a w
    have hsub : ∀ l, range (Hom.toContinuousMap ((discReps (W.2 l)).incl (i l))) ⊆
        range (Hom.toContinuousMap ((discReps (W.2 l)).incl (j l))) := by
      rintro l _ ⟨x, rfl⟩
      have hx : Hom.toContinuousMap ((discReps (W.2 l)).incl (i l) ≫ slot Φ (hi l)) x ∈
          range (Hom.toContinuousMap (unionIncl hi hc i)) := by
        rw [range_unionIncl]
        exact mem_iUnion.2 ⟨l, x, rfl⟩
      rw [← hq, Hom.toContinuousMap_comp, ContinuousMap.coe_comp] at hx
      have hx' := range_comp_subset_range _ _ hx
      rw [range_unionIncl] at hx'
      obtain ⟨m, y, hy⟩ := mem_iUnion.1 hx'
      obtain rfl : m = l := hc.eq_of_eq hy
      exact ⟨y, Hom.injective (slot Φ (hi m)) hy⟩
    choose p hp using fun l => Surface.exists_comp_eq_of_range_subset _ _ (hsub l)
    exact ⟨memberwise p, (memberwise_comp _ _).trans (congrArg memberwise (funext hp))⟩
  exists_push {i j} b w := by
    have hidx : Fam.Hom.index b = some := funext fun l =>
      (index_comp_memberwise b (fun l => (discReps (W.2 l)).incl (j l)) l).symm.trans
        ((congrArg (fun f => Fam.Hom.index f l) w).trans
          (congrFun (index_memberwise fun l => (discReps (W.2 l)).incl (i l)) l))
    obtain ⟨q, rfl⟩ : ∃ q, b = memberwise q := ⟨_, eq_memberwise b hidx⟩
    have hq : ∀ l, q l ≫ (discReps (W.2 l)).incl (j l) = (discReps (W.2 l)).incl (i l) :=
      fun l => by
      let g' := fun l => (discReps (W.2 l)).incl (i l)
      let g := fun l => q l ≫ (discReps (W.2 l)).incl (j l)
      exact (slot_memberwise g l (congrFun (index_memberwise g) l)).symm.trans
        ((slot_congr ((memberwise_comp q _).symm.trans w) _
          (congrFun (index_memberwise g') l)).trans (slot_memberwise g' l _))
    have hsub : range (Hom.toContinuousMap (unionIncl hi hc i)) ⊆
        range (Hom.toContinuousMap (unionIncl hi hc j)) := by
      rw [range_unionIncl, range_unionIncl]
      refine iUnion_mono fun l => ?_
      rw [← hq l, Category.assoc]
      simp only [Hom.toContinuousMap_comp, ContinuousMap.coe_comp]
      exact range_comp_subset_range _ _
    obtain ⟨p, hp⟩ := Surface.exists_comp_eq_of_range_subset _ _ hsub
    exact ⟨Mfld2Op.singleHom p, singleHom_comp_eq hp⟩

end FamPseudo

end FactorizationHomology.Bridge

end
