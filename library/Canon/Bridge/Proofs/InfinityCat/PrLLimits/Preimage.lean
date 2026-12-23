import Canon.Bridge.Proofs.InfinityCat.PrLLimits.FactorChain
import Canon.Bridge.Proofs.InfinityCat.PrLLimits.FilteredCofinal
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Presentability of preimages of colimit closed sets of objects

Let `Φ : A ⟶ B` preserve small colimits and let `Q` be a set of objects of `B` that is closed
under them.  If every object of `A` is the colimit of a small filtered diagram of compact
generators in which sequences have colimits, and every map from the image of a generator to an
object of `Q` factors through a compact object of `Q`, then the objects of `A` with image in `Q`
span a presentable full subcategory.  This takes the place of the fibre products of accessible
quasicategories of Lurie, *Higher topos theory*, Proposition 5.4.6.6.

## Main definitions and results

* `InfinityCat.HasSequentialResolutions`: the condition on the generators.
* `InfinityCat.hasSequentialResolutions_fullSubcomplex_preimage`: resolutions of the preimage.
* `InfinityCat.isPresentable_fullSubcomplex_preimage`: the presentability.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Every object of `A` is the colimit of a small `κ`-filtered diagram with values in `G` in
which every sequence has an edge from its first term to a vertex whose value is a colimit of the
sequence. -/
def HasSequentialResolutions (κ : Cardinal.{w}) {A : SSet.{u}} (G : Set (A _⦋0⦌)) : Prop :=
  ∀ x : A _⦋0⦌, ∃ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ A)
    (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ J ∧ (∀ k, p.app _ k ∈ G) ∧
      SSet.IsColimitCocone c ∧ coconeApex c = x ∧
      ∀ m : natNerve.{u} ⟶ J, ∃ (j : J _⦋0⦌) (h : natNerve.{u} ⊗ Δ[1] ⟶ A),
        Nonempty (Edge (m.app _ (natVertex 0)) j) ∧ ι₀ ≫ h = m ≫ p ∧
          IsColimitCocone h (p.app _ j)

/-- The nerve of the natural numbers is small. -/
theorem small_natNerve (n : SimplexCategoryᵒᵖ) : Small.{w} (natNerve.{u}.obj n) :=
  small_of_injective (f := fun (s : natNerve.{u}.obj n) (i : Fin (n.unop.len + 1)) => (s.obj i).down)
    fun _ _ h => CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (congrFun h i))
      fun _ _ _ => Subsingleton.elim _ _

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- A set closed under small colimits contains the vertex of a colimit cylinder on a small
diagram in it. -/
theorem IsClosedUnderSmallColimits.mem_of_isColimitCocone {P : Set (C _⦋0⦌)}
    (hP : IsClosedUnderSmallColimits.{w} C P) {K : SSet.{u}} (hK : ∀ n, Small.{w} (K.obj n))
    {h : K ⊗ Δ[1] ⟶ C} {y : C _⦋0⦌} (hh : IsColimitCocone h y)
    (hv : ∀ k, (ι₀ ≫ h).app _ k ∈ P) : y ∈ P := by
  obtain ⟨c, hc, hy⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hh.1
  subst hy
  exact hP K hK _ c hv (IsColimitCocone.sset (hc.symm ▸ hh))

/-- A set closed under small colimits is closed under isomorphism. -/
theorem IsClosedUnderSmallColimits.mem_of_isInvertibleEdge {P : Set (C _⦋0⦌)}
    (hP : IsClosedUnderSmallColimits.{w} C P) {y z : C _⦋0⦌} (hy : y ∈ P) (e : Edge y z)
    (he : IsInvertibleEdge e) : z ∈ P := by
  let h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C := SSet.const y
  have hh : IsColimitCocone h y :=
    isColimitCocone_const_of_isTerminal SSet.stdSimplex.isTerminalObj₀ y
  have h₀ : ι₀ ≫ h = SSet.const y := SSet.comp_const _ _
  have h₁ : ι₁ ≫ h = SSet.const y := SSet.comp_const _ _
  obtain ⟨c, c₀, c₁, hc⟩ :=
    MapEdge.exists_cls_eq (MapEdge.cls h h₀ h₁ ≫ constCls (Δ[0] : SSet.{u}) e)
  refine hP.mem_of_isColimitCocone (fun n => have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := ⟨fun a b => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩; small_subsingleton _)
    (hh.of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ e he hc.symm) fun k => ?_
  rw [c₀, SSet.const_app_vertex]
  exact hy

/-- Colimits of one diagram lie in a set closed under small colimits together. -/
theorem IsClosedUnderSmallColimits.mem_of_isColimitCocone_same {P : Set (C _⦋0⦌)}
    (hP : IsClosedUnderSmallColimits.{w} C P) {K : SSet.{u}} {h h' : K ⊗ Δ[1] ⟶ C}
    {y y' : C _⦋0⦌} (hh : IsColimitCocone h y) (hh' : IsColimitCocone h' y')
    (e₀ : ι₀ ≫ h' = ι₀ ≫ h) (hy : y ∈ P) : y' ∈ P := by
  obtain ⟨hy₁, -⟩ := id hh
  obtain ⟨hy₁', -⟩ := id hh'
  obtain ⟨_, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf e₀ hy₁'
  have he := (hh.iff_isInvertibleEdge hy₁ e₀ hy₁' e).1 hh'
  let E : Edge y y' := Edge.mk (e.map (altSlice.forget (ι₀ ≫ h))).edge
    ((e.map _).src_eq.trans (SSet.yonedaEquiv_const y))
    ((e.map _).tgt_eq.trans (SSet.yonedaEquiv_const y'))
  exact hP.mem_of_isInvertibleEdge hy E (isInvertibleEdge_of_edge_eq
    (f := e.map (altSlice.forget (ι₀ ≫ h))) rfl he)

/-- A full simplicial subset into which every object has an edge is filtered when the whole
is. -/
theorem isCardinalFiltered_fullSubcomplex {D : SSet.{u}} {κ : Cardinal.{w}}
    (hD : SSet.IsCardinalFiltered.{w} κ D) {S : Set (D _⦋0⦌)}
    (hS : ∀ d, ∃ s ∈ S, Nonempty (Edge d s)) :
    SSet.IsCardinalFiltered.{w} κ (fullSubcomplex D S : SSet.{u}) := by
  have : Quasicategory D := hD.1
  refine ⟨inferInstance, fun N q hN => ?_⟩
  obtain ⟨c⟩ := hD.2 N (q ≫ (fullSubcomplex D S).ι) hN
  obtain ⟨s, hs, ⟨e⟩⟩ := hS (coconeApex c)
  obtain ⟨G, hG₀, hG₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (coconeCylinder c) (ι₀_coconeCylinder c) (ι₁_coconeCylinder c) ≫
      constCls N e)
  have hG : ∀ z, G.app _ z ∈ S := by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : N ⟶ D => φ.app (op ⦋0⦌) k) hG₀).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 (q.app _ k).2
    · exact ((congrArg (fun φ : N ⟶ D => φ.app (op ⦋0⦌) k) hG₁).trans
        (SSet.const_app_vertex _ _)).symm ▸ hs
  have hG' : ι₀ ≫ Subcomplex.lift G (range_le_fullSubcomplex G hG) = q := by
    rw [← cancel_mono (fullSubcomplex D S).ι, Category.assoc, Subcomplex.lift_ι, hG₀]
  obtain ⟨c', -⟩ := exists_coconeCylinder_eq (p := q) (Subcomplex.lift G (range_le_fullSubcomplex G hG))
    (⟨s, (vertex_mem_fullSubcomplex_iff _).2 hs⟩ : (fullSubcomplex D S : SSet.{u}) _⦋0⦌) hG'
    (by
      rw [← cancel_mono (fullSubcomplex D S).ι, Category.assoc, Subcomplex.lift_ι, hG₁]
      ext d z
      rfl)
  exact ⟨c'⟩

variable {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]

omit [Quasicategory A] [Quasicategory B] in
/-- The preimage of a set closed under small colimits under a functor preserving them is closed
under small colimits. -/
theorem IsClosedUnderSmallColimits.preimage {Φ : A ⟶ B} (hΦ : PreservesSmallColimits.{w} Φ)
    {Q : Set (B _⦋0⦌)} (hQ : IsClosedUnderSmallColimits.{w} B Q) :
    IsClosedUnderSmallColimits.{w} A (Φ.app (op ⦋0⦌) ⁻¹' Q) := fun K hK p c hv hc => by
  have h := hQ K hK (p ≫ Φ) ((coconeSpaceMap Φ p).app _ c) hv
    ((mapsToColimit_iff Φ c).1 (hΦ K hK p c hc))
  rwa [coconeApex_coconeSpaceMap] at h

/-- **Preimages of colimit closed sets inherit sequential resolutions.**  If `Φ` preserves small
colimits, every object is resolved by generators with compact images, and every map from the
image of a generator to an object of `Q` factors through a compact object of `Q`, then the
generators with image in `Q` resolve the full subcategory of the objects with image in `Q`. -/
theorem hasSequentialResolutions_fullSubcomplex_preimage
    (hB : HasColimitsOfShape natNerve.{u} B)
    {Φ : A ⟶ B} (hΦ : PreservesSmallColimits.{w} Φ) {Q : Set (B _⦋0⦌)}
    (hQ : IsClosedUnderSmallColimits.{w} B Q) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {G : Set (A _⦋0⦌)} (hres : HasSequentialResolutions κ G)
    (hΦG : ∀ g ∈ G, IsCardinalCompact.{w} κ (Φ.app _ g))
    (hfac : ∀ g ∈ G, ∀ q ∈ Q,
      ∀ f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) (Φ.app _ g) ⟶
          Truncated.HomotopyCategory.mk q, ∃ a ∈ Q, IsCardinalCompact.{w} κ a ∧
        ∃ (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) (Φ.app _ g) ⟶
            Truncated.HomotopyCategory.mk a)
          (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) a ⟶
            Truncated.HomotopyCategory.mk q), α ≫ β = f) :
    HasSequentialResolutions (A := (fullSubcomplex A (Φ.app (op ⦋0⦌) ⁻¹' Q) : SSet.{u})) κ
      (Subtype.val ⁻¹' G) := fun x => by
  let P : Set (A _⦋0⦌) := Φ.app (op ⦋0⦌) ⁻¹' Q
  have hP : IsClosedUnderSmallColimits.{w} A P := hQ.preimage hΦ
  obtain ⟨J, hJs, p, c, hJ, hpG, hc, hcx, hseq⟩ := hres x.1
  have : Quasicategory J := hJ.1
  let d := (coconeSpaceMap Φ p).app _ c
  have hd : SSet.IsColimitCocone d := (mapsToColimit_iff Φ c).1 (hΦ J hJs p c hc)
  have hdQ : coconeApex d ∈ Q := by
    rw [coconeApex_coconeSpaceMap, hcx]
    exact (vertex_mem_fullSubcomplex_iff (P := P) _).1 x.2
  let S : Set (J _⦋0⦌) := p.app (op ⦋0⦌) ⁻¹' P
  have hS : ∀ k, ∃ s ∈ S, Nonempty (Edge k s) := fun k => by
    obtain ⟨m, hm, h', y, hh'₀, hh', hy⟩ := exists_sequence_factored hJ hκ hd
      (fun k => hΦG _ (hpG k)) (fun k => hfac _ (hpG k) _ hdQ _) hB
      (fun h y hh hv => hQ.mem_of_isColimitCocone small_natNerve hh fun n => by
        obtain ⟨⟨i⟩, rfl⟩ := (nerveEquiv (C := ULift.{u} ℕ)).symm.surjective n
        exact hv i) k
    obtain ⟨j, h, ⟨e⟩, hh₀, hh⟩ := hseq m
    have hhΦ := (preservesSmallColimits_iff Φ).1 hΦ natNerve small_natNerve _ _ hh
    subst hm
    exact ⟨j, hQ.mem_of_isColimitCocone_same hh' hhΦ
      (by rw [← Category.assoc, hh₀, Category.assoc, hh'₀]) hy, ⟨e⟩⟩
  let h := (fullSubcomplex J S).ι ▷ Δ[1] ≫ coconeCylinder c
  have hh : IsColimitCocone h (coconeApex c) :=
    (KanExtensions.isColimitCocone_precomp_iff
      (isCofinal_fullSubcomplex_of_filtered hκ.aleph0_le hJ hS) (ι₁_coconeCylinder c)).2
      (isColimitCocone_of_sset hc)
  have hhP : ∀ z, h.app _ z ∈ P := by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : J ⟶ A => φ.app (op ⦋0⦌) k.1) (ι₀_coconeCylinder c)).symm ▸
        (vertex_mem_fullSubcomplex_iff (P := S) _).1 k.2
    · exact ((congrArg (fun φ : J ⟶ A => φ.app (op ⦋0⦌) k.1) (ι₁_coconeCylinder c)).trans
        ((SSet.const_app_vertex _ _).trans hcx)).symm ▸ (vertex_mem_fullSubcomplex_iff (P := P) _).1 x.2
  let h' := Subcomplex.lift h (range_le_fullSubcomplex h hhP)
  have hh' : IsColimitCocone h' x := by
    refine isColimitCocone_of_comp_fullSubcomplex_ι h' x ?_
    rw [Subcomplex.lift_ι]
    exact hcx ▸ hh
  obtain ⟨c', hc', hc'x⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h') h' x rfl hh'.1
  refine ⟨(fullSubcomplex J S : SSet.{u}), fun n => small_subtype _ _, ι₀ ≫ h', c',
    isCardinalFiltered_fullSubcomplex hJ hS, fun k => ?_,
    IsColimitCocone.sset (by rw [hc', hc'x]; exact hh'), hc'x, fun m => ?_⟩
  · change ((ι₀ ≫ h' ≫ (fullSubcomplex A P).ι).app _ k) ∈ G
    rw [Subcomplex.lift_ι, ι₀_comp_assoc, ι₀_coconeCylinder]
    exact hpG _
  obtain ⟨j, g, ⟨e⟩, hg₀, hg⟩ := hseq (m ≫ (fullSubcomplex J S).ι)
  have hjS : j ∈ S := hP.mem_of_isColimitCocone small_natNerve hg fun n => by
    rw [hg₀]
    exact (vertex_mem_fullSubcomplex_iff (P := S) _).1 (m.app _ n).2
  have hgP : ∀ z, g.app _ z ∈ P := by
    rintro ⟨n, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : natNerve.{u} ⟶ A => φ.app (op ⦋0⦌) n) hg₀).symm ▸
        (vertex_mem_fullSubcomplex_iff (P := S) _).1 (m.app _ n).2
    · exact ((congrArg (fun φ : natNerve.{u} ⟶ A => φ.app (op ⦋0⦌) n) hg.1).trans
        (SSet.const_app_vertex _ _)).symm ▸ hjS
  let g' := Subcomplex.lift g (range_le_fullSubcomplex g hgP)
  let j' : (fullSubcomplex J S : SSet.{u}) _⦋0⦌ := ⟨j, (vertex_mem_fullSubcomplex_iff _).2 hjS⟩
  have hε : ∀ y, (SSet.yonedaEquiv.symm e.edge).app _ y ∈ S := fun y => by
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
    fin_cases i
    · exact (SSet.Edge.yonedaEquiv_symm_app_zero e).symm ▸
        (vertex_mem_fullSubcomplex_iff (P := S) _).1 (m.app _ _).2
    · exact (SSet.Edge.yonedaEquiv_symm_app_one e).symm ▸ hjS
  have hmem : e.edge ∈ (fullSubcomplex J S).obj (op ⦋1⦌) :=
    range_le_fullSubcomplex _ hε (op ⦋1⦌) ⟨SSet.yonedaEquiv (𝟙 _), by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  refine ⟨j', g', ⟨Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩, ?_, ?_⟩
  · rw [← cancel_mono (fullSubcomplex A P).ι, Category.assoc, Subcomplex.lift_ι, hg₀,
      Category.assoc, Category.assoc, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc,
      ι₀_coconeCylinder]
  · refine isColimitCocone_of_comp_fullSubcomplex_ι g' _ ?_
    rw [Subcomplex.lift_ι]
    convert hg using 1
    change ((ι₀ ≫ h' ≫ (fullSubcomplex A P).ι).app _ j') = _
    rw [Subcomplex.lift_ι, ι₀_comp_assoc, ι₀_coconeCylinder]
    rfl

/-- Generators with sequential resolutions make a cocomplete locally small quasicategory
presentable. -/
theorem isPresentable_of_hasSequentialResolutions
    (hA : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ A),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (hloc : ∀ a b : A _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace A a b), IsWeakEquivalence f)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) {G : Set (A _⦋0⦌)} [Small.{w} G]
    (hG : ∀ g ∈ G, IsCardinalCompact.{w} κ g) (hres : HasSequentialResolutions κ G) :
    IsPresentable.{w} A :=
  ⟨hA, hloc, κ, G, hκ, inferInstance, hG, fun x =>
    let ⟨K, hK, p, c, hf, hp, hc, hx, _⟩ := hres x
    ⟨K, hK, p, c, hf, hp, hc, hx⟩⟩

/-- **Preimages of colimit closed sets are presentable.**  If `Φ` preserves small colimits, `A`
has compact generators with sequential resolutions and compact images, and every map from the
image of a generator to an object of `Q` factors through a compact object of `Q`, then the full
subcategory of the objects with image in `Q` is presentable. -/
theorem isPresentable_fullSubcomplex_preimage
    (hA : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ A),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (hB : HasColimitsOfShape natNerve.{u} B)
    (hloc : ∀ a b : A _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace A a b), IsWeakEquivalence f)
    {Φ : A ⟶ B} (hΦ : PreservesSmallColimits.{w} Φ) {Q : Set (B _⦋0⦌)}
    (hQ : IsClosedUnderSmallColimits.{w} B Q) {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {G : Set (A _⦋0⦌)} [Small.{w} G] (hG : ∀ g ∈ G, IsCardinalCompact.{w} κ g)
    (hres : HasSequentialResolutions κ G)
    (hΦG : ∀ g ∈ G, IsCardinalCompact.{w} κ (Φ.app _ g))
    (hfac : ∀ g ∈ G, ∀ q ∈ Q,
      ∀ f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) (Φ.app _ g) ⟶
          Truncated.HomotopyCategory.mk q, ∃ a ∈ Q, IsCardinalCompact.{w} κ a ∧
        ∃ (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) (Φ.app _ g) ⟶
            Truncated.HomotopyCategory.mk a)
          (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj B) a ⟶
            Truncated.HomotopyCategory.mk q), α ≫ β = f) :
    IsPresentable.{w} (fullSubcomplex A (Φ.app (op ⦋0⦌) ⁻¹' Q) : SSet.{u}) := by
  let P : Set (A _⦋0⦌) := Φ.app (op ⦋0⦌) ⁻¹' Q
  have : Small.{w} (Subtype.val ⁻¹' G : Set ((fullSubcomplex A P : SSet.{u}) _⦋0⦌)) :=
    small_of_injective (f := fun s : (Subtype.val ⁻¹' G : Set _) => (⟨_, s.2⟩ : G))
      fun s t h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  have hP : IsClosedUnderSmallColimits.{w} A P := hQ.preimage hΦ
  refine isPresentable_of_hasSequentialResolutions (fun K hK p => ?_)
    (exists_small_homSpace_fullSubcomplex hloc) hκ (G := Subtype.val ⁻¹' G)
    (fun s hs => hP.isCardinalCompact hA s (hG _ hs))
    (hasSequentialResolutions_fullSubcomplex_preimage hB hΦ hQ hκ hres hΦG hfac)
  obtain ⟨c, hc, -⟩ := hP.exists_isColimitCocone hA K hK p
  exact ⟨c, hc⟩

end InfinityCat
