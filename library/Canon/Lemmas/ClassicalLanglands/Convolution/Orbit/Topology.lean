/-
Zariski topology on points of functors: continuity and dimension bounds.
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Mathlib.Topology.KrullDimension

/-!
# Dimension of sets of points of a functor

Natural transformations are continuous for the Zariski topology on points, and the dimension of a
set that is covered by finitely many closed sets is bounded by theirs.

## Main results

* `AlgebraicGeometry.continuous_zariskiTopologyPoints`: natural transformations are continuous.
* `AlgebraicGeometry.isHomeomorph_zariskiTopologyPoints`: natural isomorphisms are homeomorphisms.
* `AlgebraicGeometry.topologicalKrullDim_le_of_subset_biUnion`: the bound by a finite closed cover.
-/

universe u v w

open CategoryTheory Topology TopologicalSpace

namespace AlgebraicGeometry

section Functors

variable {k : Type u} [CommRing k] {F : CommAlgCat.{u} k ⥤ Type v} {G : CommAlgCat.{u} k ⥤ Type w}

/-- A family of maps of points, natural in the algebra, pulls a closed subfunctor back to a closed
subfunctor. -/
theorem IsClosedSubfunctor.exists_comap {Z : Subfunctor G} (hZ : IsClosedSubfunctor Z)
    (η : ∀ R, F.obj R → G.obj R)
    (hη : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) x, η S (F.map φ x) = G.map φ (η R x)) :
    ∃ W : Subfunctor F, IsClosedSubfunctor W ∧ ∀ R, W.obj R = η R ⁻¹' Z.obj R := by
  refine ⟨{ obj := fun R => η R ⁻¹' Z.obj R, map := fun {R S} φ x hx => ?_ }, fun R x => ?_,
    fun R => rfl⟩
  · show η S (F.map φ x) ∈ Z.obj S
    rw [hη φ x]
    exact Z.map φ hx
  · obtain ⟨I, hI⟩ := hZ R (η R x)
    refine ⟨I, fun S φ => ?_⟩
    show η S (F.map φ x) ∈ Z.obj S ↔ _
    rw [hη φ x]
    exact hI S φ

/-- A family of maps of points, natural in the algebra, is continuous on `k`-points. -/
theorem continuous_zariskiTopologyPoints [IsDomain k] (η : ∀ R, F.obj R → G.obj R)
    (hη : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) x, η S (F.map φ x) = G.map φ (η R x)) :
    Continuous[zariskiTopologyPoints F, zariskiTopologyPoints G] (η (CommAlgCat.of k k)) := by
  rw [@continuous_iff_isClosed _ _ (zariskiTopologyPoints F) (zariskiTopologyPoints G)]
  intro s hs
  obtain ⟨Z, hZ, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 hs
  obtain ⟨W, hW, hW'⟩ := hZ.exists_comap η hη
  exact isClosed_zariskiTopologyPoints_iff.2 ⟨W, hW, hW' _⟩

/-- A natural isomorphism is a homeomorphism on `k`-points. -/
theorem isHomeomorph_zariskiTopologyPoints [IsDomain k] {G : CommAlgCat.{u} k ⥤ Type v}
    (e : F ≅ G) :
    @IsHomeomorph _ _ (zariskiTopologyPoints F) (zariskiTopologyPoints G)
      (e.hom.app (CommAlgCat.of k k)) := by
  let := zariskiTopologyPoints (k := k) F
  let := zariskiTopologyPoints (k := k) G
  refine isHomeomorph_iff_exists_homeomorph.2
    ⟨{ toFun := e.hom.app (CommAlgCat.of k k)
       invFun := e.inv.app (CommAlgCat.of k k)
       left_inv := fun x => Iso.hom_inv_id_app_apply e _ x
       right_inv := fun x => Iso.inv_hom_id_app_apply e _ x
       continuous_toFun := continuous_zariskiTopologyPoints (fun R => e.hom.app R)
         fun φ x => NatTrans.naturality_apply e.hom φ x
       continuous_invFun := continuous_zariskiTopologyPoints (fun R => e.inv.app R)
         fun φ x => NatTrans.naturality_apply e.inv φ x }, rfl⟩

end Functors

section Dimension

variable {T : Type v} [TopologicalSpace T]

/-- The dimension of a subset is at most that of a larger one. -/
theorem topologicalKrullDim_mono {s t : Set T} (h : s ⊆ t) :
    topologicalKrullDim s ≤ topologicalKrullDim t :=
  (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- A space covered by finitely many closed subsets of dimension at most `d` has dimension at
most `d`: the top of a chain of irreducible closed subsets lies in one of them. -/
theorem topologicalKrullDim_le_of_forall_mem {ι : Type w} [Finite ι] (C : ι → Set T)
    (hC : ∀ i, IsClosed (C i)) (hcov : ∀ x, ∃ i, x ∈ C i) {d : WithBot ℕ∞}
    (hd : ∀ i, topologicalKrullDim (C i) ≤ d) : topologicalKrullDim T ≤ d := by
  classical
  refine iSup_le fun p => ?_
  have := Fintype.ofFinite ι
  obtain ⟨_, hi, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1 p.last.2
    (Finset.univ.image C)
    (fun z hz => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact hC i)
    (fun x _ => by
      obtain ⟨i, hi⟩ := hcov x
      exact ⟨C i, by simp, hi⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
  refine le_trans ?_ (hd i)
  let q : LTSeries (IrreducibleCloseds (C i)) := LTSeries.mk p.length
    (fun j => ⟨Subtype.val ⁻¹' (p j : Set T), by
      have hj : (p j : Set T) ⊆ C i := fun x hx => hsub ((p.monotone (Fin.le_last j)) hx)
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := (p j).2.1
        exact ⟨⟨x, hj hx⟩, hx⟩
      · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
        obtain ⟨z, hz, hzU, hzV⟩ := (p j).2.2 U V hU hV ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
        exact ⟨⟨z, hj hz⟩, hz, hzU, hzV⟩,
      (p j).3.preimage continuous_subtype_val⟩)
    fun a b hab => by
      refine lt_of_le_of_ne (fun x hx => (p.strictMono hab).le hx) fun he => ?_
      refine (p.strictMono hab).ne (IrreducibleCloseds.ext ?_)
      ext x
      refine ⟨fun hx => (p.strictMono hab).le hx, fun hx => ?_⟩
      have hxC : x ∈ C i := hsub ((p.monotone (Fin.le_last b)) hx)
      exact (congrArg (fun Z : IrreducibleCloseds (C i) => (⟨x, hxC⟩ : C i) ∈ (Z : Set (C i)))
        he).mpr hx
  exact le_iSup_of_le q le_rfl

/-- A set contained in the union of finitely many closed sets of dimension at most `d` has
dimension at most `d`. -/
theorem topologicalKrullDim_le_of_subset_biUnion {ι : Type w} {t : Set ι} (ht : t.Finite)
    (C : ι → Set T) (hC : ∀ i ∈ t, IsClosed (C i)) {s : Set T} (hs : s ⊆ ⋃ i ∈ t, C i)
    {d : WithBot ℕ∞} (hd : ∀ i ∈ t, topologicalKrullDim (C i) ≤ d) :
    topologicalKrullDim s ≤ d := by
  have := ht.to_subtype
  refine topologicalKrullDim_le_of_forall_mem (fun i : t => (Subtype.val : s → T) ⁻¹' C i)
    (fun i => (hC i i.2).preimage continuous_subtype_val) (fun x => ?_) fun i => ?_
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (hs x.2)
    exact ⟨⟨i, hi⟩, hx⟩
  · refine le_trans (IsInducing.topologicalKrullDim_le
      (f := fun x : ((Subtype.val : s → T) ⁻¹' C i) => (⟨x.1.1, x.2⟩ : C i.1)) ?_) (hd i i.2)
    exact (IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict fun x => x.2

end Dimension

end AlgebraicGeometry
