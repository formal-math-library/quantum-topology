import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CoveringColimit
import Canon.Bridge.Proofs.InfinityCat.ThinNerve
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.OpensDiagram

/-!
# Colimits over covering families of open subsets of a surface

Let `G` be a map out of the underlying ∞-category of surfaces whose value at a surface is the
colimit of its values at the discs lying in the members of any family of open subsets that
contains each finite set of points in a member.  Then for a diagram of open subsets with this
covering property, whose indices above a given disc are weakly contractible, the value at the
surface is the colimit over the diagram.  For a function to `[-1, 1]` this applies to the
preimages of the disc-like open subsets that contain both end points, as these sets are closed
under intersections and every finite subset of `[-1, 1]` lies in one of them.

## Main definitions

* `FactorizationHomology.Bridge.HasDiscDescent`: the hypothesis on `G`.

## Main results

* `FactorizationHomology.Bridge.HasDiscDescent.isColimitCylinder_cover`
* `FactorizationHomology.Bridge.HasDiscDescent.isColimitCylinder_containsEnds`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits Set TopologicalSpace

universe u w

noncomputable section

namespace FactorizationHomology

namespace IntervalOp

/-- The intersection of two basic intervals of `[-1, 1]` is disc-like. -/
theorem IsBasic.isDiscLike_inter {U U' : Set ℝ} (h : IsBasic (Icc (-1 : ℝ) 1) U)
    (h' : IsBasic (Icc (-1 : ℝ) 1) U') : IsDiscLike (Icc (-1 : ℝ) 1) (U ∩ U') := by
  rcases (U ∩ U').eq_empty_or_nonempty with he | hne
  · rw [he]
    exact isDiscLike_empty _
  obtain ⟨O, hO, hUO⟩ := h.2.2.2.1
  obtain ⟨O', hO', hUO'⟩ := h'.2.2.2.1
  refine IsBasic.isDiscLike ⟨inter_subset_left.trans h.1, hne, h.2.2.1.inter h'.2.2.1,
    ⟨O ∩ O', hO.inter hO', by rw [hUO, hUO', inter_inter_inter_comm, inter_self]⟩, fun hc ↦ ?_⟩
  have hU : ∀ z, z ∈ U ↔ z ∈ O ∧ z ∈ Icc (-1 : ℝ) 1 := fun z ↦ by rw [hUO]; rfl
  have hU' : ∀ z, z ∈ U' ↔ z ∈ O' ∧ z ∈ Icc (-1 : ℝ) 1 := fun z ↦ by rw [hUO']; rfl
  have hJ : Icc (-1 : ℝ) 1 ⊆ U ∩ U' := by
    intro x hx
    by_contra hn
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hzJ, hz, hz'⟩ := isPreconnected_Icc (O ∩ O') (U ∩ U')ᶜ (hO.inter hO')
      hc.isClosed.isOpen_compl (fun z _ ↦ (em (z ∈ U ∩ U')).imp
        (fun h ↦ ⟨((hU z).1 h.1).1, ((hU' z).1 h.2).1⟩) id)
      ⟨y, h.1 hy.1, ((hU y).1 hy.1).1, ((hU' y).1 hy.2).1⟩ ⟨x, hx, hn⟩
    exact hz' ⟨(hU z).2 ⟨hz.1, hzJ⟩, (hU' z).2 ⟨hz.2, hzJ⟩⟩
  have hUU : U ∩ U' = U := inter_eq_left.2 fun x hx ↦ (hJ (h.1 hx)).2
  exact h.2.2.2.2 (hUU ▸ hc)

/-- The disc-like open subsets of `[-1, 1]` are closed under intersections. -/
theorem IsDiscLike.inter {U U' : Set ℝ} (h : IsDiscLike (Icc (-1 : ℝ) 1) U)
    (h' : IsDiscLike (Icc (-1 : ℝ) 1) U') : IsDiscLike (Icc (-1 : ℝ) 1) (U ∩ U') := by
  obtain ⟨k, I, hI, hd, rfl⟩ := h
  obtain ⟨k', I', hI', hd', rfl⟩ := h'
  rw [iUnion_inter]
  refine IsDiscLike.iUnion (fun i ↦ ?_) fun i j hij ↦ (hd hij).mono inter_subset_left
    inter_subset_left
  rw [inter_iUnion]
  exact IsDiscLike.iUnion (fun j ↦ (hI i).isDiscLike_inter (hI' j)) fun i j hij ↦
    (hd' hij).mono inter_subset_right inter_subset_right

/-- A finite subset of `[-1, 1]` lies in a disc-like open subset with both end points. -/
theorem exists_isDiscLike_superset_of_finite {S : Set ℝ} (hS : S.Finite)
    (hJ : S ⊆ Icc (-1 : ℝ) 1) :
    ∃ U, IsDiscLike (Icc (-1 : ℝ) 1) U ∧ (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U ∧ S ⊆ U := by
  obtain ⟨a, ha, haS⟩ := (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).exists_notMem_finite hS
  refine ⟨_, isDiscLike_Ico_union_Ioc ha.1 le_rfl ha.2, Or.inl ⟨le_rfl, ha.1⟩,
    Or.inr ⟨ha.2, le_rfl⟩, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x a with h | h | h
  exacts [Or.inl ⟨(hJ hx).1, h⟩, absurd (h ▸ hx) haS, Or.inr ⟨h, (hJ hx).2⟩]

/-- The disc-like open subsets of `[-1, 1]` with both end points, as an ordered set. -/
abbrev EndsSet : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IsDiscLike (Icc (-1 : ℝ) 1) U ∧ (-1 : ℝ) ∈ U ∧ (1 : ℝ) ∈ U}

end IntervalOp

namespace Bridge

open SSet

variable {s : Bool} {Y : SSet.{u + 1}}
  (G : (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ Y)

/-- The values of a map on surfaces along the open subsets of `M` followed by `M`. -/
abbrev opensValues (M : Surface.{u} s) : CategoryTheory.nerve M.OpensOver ⟶ Y :=
  Mfld2Op.opensMap M ≫ G

/-- The elements standing for the open subsets with the property `P` which lie in a member of
the family `𝒰`. -/
def discOpensIn {M : Surface.{u} s} (P : Opens M → Prop) (𝒰 : Set (Opens M)) : Set M.OpensOver :=
  {b | ∃ V : Opens M, b = (ULift.up V : ULift.{u + 1} (Opens M)) ∧ P V ∧ ∃ U ∈ 𝒰, V ≤ U}

/-- The values of `G` have descent along the open subsets with the property `P`: at the surface,
and at each of its open subsets, the value is the colimit of those at the subsets with the
property lying in the members of any family of open subsets that has a member around each finite
set of the points in `pts`. -/
def HasDiscDescent (M : Surface.{u} s) (P : Opens M → Prop) (pts : Set M) : Prop :=
  ∀ (a : M.OpensOver) (𝒰 : Set (Opens M))
    (hle : ∀ U ∈ 𝒰, ((ULift.up U : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ a),
    (∀ S : Set M, S.Finite → S ⊆ pts →
      (∀ x ∈ S, ∀ W : Opens M, a = (ULift.up W : ULift.{u + 1} (Opens M)) → x ∈ W) →
      ∃ U ∈ 𝒰, S ⊆ U) →
    IsColimitCylinder
      (coneChain (partIncl (discOpensIn P 𝒰)) a
        (by
          rintro ⟨b, V, rfl, -, U, hU, hVU⟩
          exact le_trans (WithTop.coe_le_coe.2 hVU) (hle U hU)) ≫ opensValues G M)
      ((opensValues G M).app _ (elementVertex a))

variable {G} {M : Surface.{u} s} {P : Opens M → Prop} {pts : Set M}

/-- **Descent along a diagram of open subsets.** The value at the surface, or at one of its open
subsets, is the colimit over a diagram of open subsets below it which contains each finite set in
a member and whose indices above each disc are weakly contractible. -/
theorem HasDiscDescent.isColimitCylinder_cover [Quasicategory Y] (h : HasDiscDescent G M P pts)
    {T : Type (u + 1)} [Category.{u + 1} T] (W : T → Opens M)
    (hW : ∀ {t t'}, (t ⟶ t') → W t ≤ W t') (a : M.OpensOver)
    (hle : ∀ t, ((ULift.up (W t) : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ a)
    (hcover : ∀ S : Set M, S.Finite → S ⊆ pts →
      (∀ x ∈ S, ∀ U : Opens M, a = (ULift.up U : ULift.{u + 1} (Opens M)) → x ∈ U) →
      ∃ t, S ⊆ W t)
    (hcontr : ∀ V : Opens M, P V → (∃ t, V ≤ W t) → Canon.IsWeakEquivalence (terminal.from
      (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun t : T ↦ V ≤ W t)))) :
    IsColimitCylinder
      (coneChain (T := T)
        { obj := fun t ↦ ((ULift.up (W t) : ULift.{u + 1} (Opens M)) : M.OpensOver)
          map := fun a ↦ homOfLE (WithTop.coe_le_coe.2 (hW a)) }
        a hle ≫ opensValues G M)
      ((opensValues G M).app _ (elementVertex a)) := by
  let f : T ⥤ M.OpensOver :=
    { obj := fun t ↦ ((ULift.up (W t) : ULift.{u + 1} (Opens M)) : M.OpensOver)
      map := fun a ↦ homOfLE (WithTop.coe_le_coe.2 (hW a)) }
  have hR : ∀ U ∈ range W, ((ULift.up U : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ a := by
    rintro _ ⟨t, rfl⟩
    exact hle t
  refine (isColimitCylinder_coneChain_iff (f := f) (B := discOpensIn P (range W)) hle ?_
    (opensValues G M) (fun t ↦ ?_) ?_).2 (h a (range W) hR fun S hS hpts hmem ↦ ?_)
  · rintro b ⟨V, rfl, -, U, ⟨t, rfl⟩, hVU⟩
    exact le_trans (WithTop.coe_le_coe.2 hVU) (hle t)
  · have e : {b | b ∈ discOpensIn P (range W) ∧ b ≤ f.obj t} = discOpensIn P {W t} := by
      ext b
      constructor
      · rintro ⟨⟨V, rfl, hV, -⟩, hle⟩
        exact ⟨V, rfl, hV, W t, rfl, (WithTop.coe_le_coe (α := ULift.{u + 1} (Opens M))
          (b := ULift.up V) (a := ULift.up (W t))).1 hle⟩
      · rintro ⟨V, rfl, hV, U, hU, hVU⟩
        rw [mem_singleton_iff.1 hU] at hVU
        exact ⟨⟨V, rfl, hV, W t, mem_range_self t, hVU⟩, WithTop.coe_le_coe.2 hVU⟩
    have h' := h (f.obj t) {W t} (fun U hU ↦ by rw [mem_singleton_iff.1 hU])
      fun S _ _ hmem ↦ ⟨W t, rfl, fun x hx ↦ hmem x hx (W t) rfl⟩
    revert h'
    generalize_proofs p₁ p₂
    revert p₁ p₂
    rw [e]
    exact fun _ _ h ↦ h
  · rintro b ⟨V, rfl, hV, U, ⟨t, rfl⟩, hVU⟩
    have e : (fun t' : T ↦ ((ULift.up V : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ f.obj t') =
        fun t' ↦ V ≤ W t' := funext fun t' ↦ propext WithTop.coe_le_coe
    rw [e]
    exact hcontr V hV ⟨t, hVU⟩
  · obtain ⟨t, ht⟩ := hcover S hS hpts hmem
    exact ⟨W t, mem_range_self t, ht⟩

/-- The preimages of the disc-like open subsets with both end points form a colimit. -/
theorem HasDiscDescent.isColimitCylinder_containsEnds [Quasicategory Y]
    (h : HasDiscDescent G M P pts) (f : C(M, ℝ)) (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) :
    IsColimitCylinder
      (coneChain (T := IntervalOp.EndsSet.{u})
        { obj := fun t ↦ ((ULift.up (M.preimageOpens f hf ⟨t.down.1, t.down.2.1⟩) :
            ULift.{u + 1} (Opens M)) : M.OpensOver)
          map := fun a ↦ homOfLE (WithTop.coe_le_coe.2 fun _ hx ↦ (leOfHom a) hx) }
        (⊤ : M.OpensOver) (fun _ ↦ le_top) ≫ opensValues G M)
      ((opensValues G M).app _ (elementVertex (⊤ : M.OpensOver))) := by
  refine h.isColimitCylinder_cover (T := IntervalOp.EndsSet.{u})
    (fun t ↦ M.preimageOpens f hf ⟨t.down.1, t.down.2.1⟩) (fun a _ hx ↦ (leOfHom a) hx)
    ⊤ (fun _ ↦ le_top) (fun S hS _ _ ↦ ?_) fun V _ ⟨t₀, ht₀⟩ ↦ ?_
  · obtain ⟨U, hU, h₁, h₂, hSU⟩ := IntervalOp.exists_isDiscLike_superset_of_finite
      (hS.image f) (fun _ ⟨x, _, e⟩ ↦ e ▸ hf x)
    exact ⟨⟨⟨U, hU, h₁, h₂⟩⟩, fun x hx ↦ hSU ⟨x, hx, rfl⟩⟩
  · have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : IntervalOp.EndsSet.{u} ↦
        V ≤ M.preimageOpens f hf ⟨t.down.1, t.down.2.1⟩) := fun _ _ ↦
      ⟨fun _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    refine isWeakEquivalence_terminalFrom_nerve_of_choice
      (fun t ↦ ⟨⟨⟨t.obj.down.1 ∩ t₀.down.1, t.obj.down.2.1.inter t₀.down.2.1,
        ⟨t.obj.down.2.2.1, t₀.down.2.2.1⟩, ⟨t.obj.down.2.2.2, t₀.down.2.2.2⟩⟩⟩,
        fun x hx ↦ ⟨t.property hx, ht₀ hx⟩⟩) ⟨t₀, ht₀⟩ (fun t ↦ ?_) (fun t ↦ ?_) fun {t t'} a ↦ ?_
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx ↦ hx.1)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx ↦ hx.2)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx ↦ ⟨(leOfHom a.hom) hx.1, hx.2⟩)⟩

end Bridge

end FactorizationHomology

end
