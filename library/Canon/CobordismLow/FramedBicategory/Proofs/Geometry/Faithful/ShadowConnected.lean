import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.TreeConnected
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedShadow
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Separation

/-!
# Connected surfaces from the oriented shadow

A straight 2-bordism between closed Moore bordisms is connected when its slab is, so a framed
class is connected when the class of the bordism category under it is that of a connected
bordism. At an oriented Frobenius object with connected curve the framed classes over the
operations are connected. Hence the unit, the products, the coproducts and the coproducts of the
unit reach above, and this is kept under conjugation by framed isomorphisms.

## Main results

* `CobordismLow.FramedTwoCell.hasConnectedSurface_of_underlies`
* `CobordismLow.FramedTwoCell.reachesAbove_of_underlies_mul` and the same for the unit, the
  coproduct and the coproduct of the unit.
-/

open Set CategoryTheory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategory SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow

variable {σ : Type} [InvolutiveNeg σ]

/-- A straight surface is connected when its points in the slab are. -/
theorem isPreconnected_carrier_of_isStraight
    {M N : MooreBordism (BordismPoints.empty : BordismPoints σ) BordismPoints.empty}
        {S : TwoBordism M N}
    {a b : ℝ} (h : S.IsStraight a b)
    (hslab : IsPreconnected (S.toSubmanifold.carrier ∩ heightSlab a b)) :
    IsPreconnected S.toSubmanifold.carrier := by
  have hab : a ≤ b := by linarith [h.le]
  -- each point moves vertically into the slab
  have hjoin : ∀ p ∈ S.toSubmanifold.carrier, ∃ A ⊆ S.toSubmanifold.carrier,
      IsPreconnected A ∧ p ∈ A ∧ ∃ q ∈ A, q ∈ S.toSubmanifold.carrier ∩ heightSlab a b := by
    intro p hp
    rcases lt_trichotomy a p.1 with hpa | hpa | hpa
    · rcases le_or_gt p.1 b with hpb | hpb
      · exact ⟨{p}, singleton_subset_iff.2 hp, isPreconnected_singleton, rfl, p, rfl, hp, hpa.le,
          hpb⟩
      · have hs : ∀ s ∈ Ici b, ((s, p.2) : SurfaceAmbient) ∈ S.toSubmanifold.carrier :=
          fun s (hs : b ≤ s) ↦ (h.mem_top (show b - 1 < s by linarith)).2
            ((h.mem_top (show b - 1 < p.1 by linarith)).1 hp)
        exact ⟨(fun s : ℝ ↦ ((s, p.2) : SurfaceAmbient)) '' Ici b,
          by rintro _ ⟨s, hs', rfl⟩; exact hs s hs', isPreconnected_Ici.image _ (by fun_prop),
          ⟨p.1, hpb.le, rfl⟩, (b, p.2), ⟨b, mem_Ici.2 le_rfl, rfl⟩, hs b (mem_Ici.2 le_rfl), hab,
              le_rfl⟩
    · exact ⟨{p}, singleton_subset_iff.2 hp, isPreconnected_singleton, rfl, p, rfl, hp, hpa.le,
        hpa ▸ hab⟩
    · have hs : ∀ s ∈ Iic a, ((s, p.2) : SurfaceAmbient) ∈ S.toSubmanifold.carrier :=
        fun s (hs : s ≤ a) ↦ (h.mem_bottom (show s < a + 1 by linarith)).2
          ((h.mem_bottom (show p.1 < a + 1 by linarith)).1 hp)
      exact ⟨(fun s : ℝ ↦ ((s, p.2) : SurfaceAmbient)) '' Iic a,
        by rintro _ ⟨s, hs', rfl⟩; exact hs s hs', isPreconnected_Iic.image _ (by fun_prop),
        ⟨p.1, hpa.le, rfl⟩, (a, p.2), ⟨a, mem_Iic.2 le_rfl, rfl⟩, hs a (mem_Iic.2 le_rfl), le_rfl,
            hab⟩
  refine isPreconnected_of_forall_pair fun x hx y hy ↦ ?_
  obtain ⟨A, hAS, hA, hxA, q, hq, hqD⟩ := hjoin x hx
  obtain ⟨B, hBS, hB, hyB, r, hr, hrD⟩ := hjoin y hy
  exact ⟨A ∪ S.toSubmanifold.carrier ∩ heightSlab a b ∪ B,
    union_subset (union_subset hAS inter_subset_left) hBS, .inl (.inl hxA), .inr hyB,
    (hA.union q hq hqD hslab).union r (.inr hrD) hr hB⟩

variable {M N : MooreBordism (BordismPoints.empty : BordismPoints ℤˣ) BordismPoints.empty}

/-- Representatives of a class with the class of a connected bordism are connected. -/
theorem isPreconnected_carrier_of_toBord_eq {θ : TwoCell M N}
    (W : Bordism M.closedManifold N.closedManifold) [ConnectedSpace W.carrier]
    (hθ : TwoCell.toBord θ = Bord.homMk W) {S : TwoBordism M N} (hS : TwoCell.mk S = θ) :
    IsPreconnected S.toSubmanifold.carrier := by
  obtain ⟨a, b, -, -, h⟩ := S.exists_isStraight 0
  rw [← hS, TwoCell.toBord_mk h] at hθ
  obtain ⟨φ, -⟩ := Bord.homMk_eq_iff.1 hθ
  have : ConnectedSpace h.slab.toBordism.carrier :=
    φ.symm.surjective.connectedSpace φ.symm.continuous
  have hc : IsPreconnected (range fun z : h.slab.toBordism.carrier ↦
      S.surfaceVal (h.slab.homeomorphCarrier z).val) :=
    isPreconnected_range ((S.isEmbedding_surfaceVal.continuous.comp continuous_subtype_val).comp
      h.slab.homeomorphCarrier.continuous)
  refine isPreconnected_carrier_of_isStraight h ?_
  convert hc using 1
  ext q
  constructor
  · rintro ⟨hq, hq'⟩
    obtain ⟨z, rfl⟩ := S.range_surfaceVal.ge hq
    exact ⟨h.slab.homeomorphCarrier.symm ⟨z, hq'⟩, by simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨S.range_surfaceVal.le ⟨_, rfl⟩, (h.slab.homeomorphCarrier z).2⟩

variable {X Y : FramedPoints} {M N P : FramedBordism X Y}

/-- A connected 2-bordism with a nonempty top reaches above. -/
theorem FramedTwoBordism.reachesAbove_of_isPreconnected (S : FramedTwoBordism M N)
    (hS : IsPreconnected S.toSurface.carrier) (hN : N.toSurface.carrier.Nonempty) :
    S.toSurface.ReachesAbove := by
  intro p hp a
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨q, hq⟩ := hN
  refine ⟨S.toSurface.carrier, subset_rfl, hS, hp, (max a b + 1, q.2), ?_,
    show a < max a b + 1 by linarith [le_max_left a b]⟩
  exact (hb _ (show b < max a b + 1 by linarith [le_max_right a b])).1.2
    ((N.isHeightInvariant.mem_iff _ q).1 hq)

/-- A 2-bordism reaching above to an empty curve is empty. -/
theorem FramedTwoBordism.carrier_eq_empty (S : FramedTwoBordism M N)
    (hS : S.toSurface.ReachesAbove) (hN : N.toSurface.carrier = ∅) :
    S.toSurface.carrier = ∅ := by
  obtain ⟨b, hb⟩ := S.exists_top
  refine eq_empty_iff_forall_notMem.2 fun p hp ↦ ?_
  obtain ⟨A, hAS, -, -, q, hq, hqb⟩ := hS p hp b
  exact hN.le ((hb q hqb).1.1 (hAS hq))

namespace FramedTwoCell

/-- A connected class with a nonempty target reaches above. -/
theorem HasConnectedSurface.reachesAbove {x : M ⟶ N} (hx : HasConnectedSurface x)
    (hN : N.toSurface.carrier.Nonempty) : ReachesAbove x :=
  fun S hS ↦ S.reachesAbove_of_isPreconnected (hx S hS) hN

/-- Following a connected class by one reaching above to an empty curve keeps it connected. -/
theorem HasConnectedSurface.comp_of_empty {x : M ⟶ N} {y : N ⟶ P} (hx : HasConnectedSurface x)
    (hy : ReachesAbove y) (hP : P.toSurface.carrier = ∅) : HasConnectedSurface (x ≫ y) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep x
  obtain ⟨T, rfl⟩ := FramedTwoCell.exists_rep y
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  change HasConnectedSurface ((mk S).vcomp (mk T))
  rw [vcomp_mk hU]
  refine hasConnectedSurface_mk ?_
  obtain ⟨m, c, hlow, hhigh, hmoveS, -⟩ := hU.exists_split
  have hT : ∀ q, q ∉ (T.toSurface.translate c 0).carrier := fun q hq ↦
    (T.carrier_eq_empty (hy T rfl) hP).le (FramedSurface.mem_translate.1 hq)
  convert hx S rfl using 1
  ext q
  rcases le_total q.1 m with hm | hm
  · exact hlow q hm
  · exact iff_of_false (fun hq ↦ hT q ((hhigh q hm).1 hq))
      fun hq ↦ hT (m, q.2) ((hhigh _ le_rfl).1 ((hlow (m, q.2) le_rfl).2 (hmoveS q hm hq m le_rfl)))

/-- A connected class between isomorphic bordisms, the new target having an empty curve. -/
theorem HasConnectedSurface.of_conj {M' N' : FramedBordism X Y} (e : M ≅ M') (e' : N ≅ N')
    (hN : N'.toSurface.carrier = ∅) {x : M ⟶ N}
    (h : HasConnectedSurface (e.inv ≫ x ≫ e'.hom)) : HasConnectedSurface x := by
  have hN' : N.toSurface.carrier = ∅ := by
    obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep e'.hom
    have hS' := S.carrier_eq_empty (reachesAbove_of_isIso e'.hom S hS) hN
    obtain ⟨b, hb⟩ := S.exists_bottom
    refine eq_empty_iff_forall_notMem.2 fun q hq ↦ hS'.le ((hb (b - 1, q.2) ?_).1.2
      ((N.isHeightInvariant.mem_iff _ q).1 hq))
    change b - 1 < b
    linarith
  have hx : x = e.hom ≫ ((e.inv ≫ x ≫ e'.hom) ≫ e'.inv) := by simp
  rw [hx]
  exact (reachesAbove_of_isIso _).comp_hasConnectedSurface
    (h.comp_of_empty (reachesAbove_of_isIso _) hN')

variable {X' Y' : Canon.BordismPoints ℤˣ} {A B C : Canon.MooreBordism X' Y'}

/-- A class over a vertical composite between the empty objects is cut at the middle. -/
theorem Underlies.exists_eq_vcomp (hX : X.carrier = ∅) (hY : Y.carrier = ∅) {x : M ⟶ N}
    {f : A ⟶ B} {g : B ⟶ C} (h : Underlies x (f ≫ g)) :
    ∃ (R : FramedBordism X Y) (a : M ⟶ R) (b : R ⟶ N),
      x = a ≫ b ∧ Underlies a f ∧ Underlies b g := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  obtain ⟨R, a, b, rfl, hx, ha, hb⟩ :=
    FramedTwoCell.exists_eq_vcomp hX hY x f g h.eq_oriented.symm
  simp only [CategoryTheory.eqToHom_refl, Category.comp_id, Category.id_comp] at ha hb
  exact ⟨R, a, b, hx, ha ▸ .oriented a, hb ▸ .oriented b⟩

end FramedTwoCell

end CobordismLow

namespace CobordismLow.FramedTwoCell

variable {X Y : FramedPoints} {M N : FramedBordism X Y}
  {A B : (unit : BordismPoints ℤˣ) ⟶ unit}

/-- A framed class is connected when the class of the bordism category under it is that of a
connected bordism. -/
theorem hasConnectedSurface_of_underlies {x : M ⟶ N} {θ : A ⟶ B} (h : Underlies x θ)
    (W : Bordism (MooreBordism.closedManifold A) (MooreBordism.closedManifold B))
    [ConnectedSpace W.carrier] (hθ : MooreBordism.endComparison.map θ = Bord.homMk W) :
    HasConnectedSurface x := by
  obtain ⟨-, -, S, T, rfl, hT, hST⟩ := h
  refine hasConnectedSurface_mk ?_
  have hc := isPreconnected_carrier_of_toBord_eq W hθ hT
  rw [hST] at hc
  exact hc

/-- A bordism over one with a nonempty curve has a nonempty cylinder. -/
theorem nonempty_carrier_of_underlies [Nonempty (MooreBordism.closedManifold A).carrier]
    (h : M.Underlies A) : M.toSurface.carrier.Nonempty := by
  obtain ⟨z⟩ := ‹Nonempty (MooreBordism.closedManifold A).carrier›
  refine ⟨(0, A.toSubmanifold.incl z), ?_⟩
  change ((0 : ℝ), A.toSubmanifold.incl z) ∈ M.toSurface.orientation.carrier
  rw [← h.cylinder_eq]
  exact ⟨trivial, A.toSubmanifold.incl_mem z⟩

variable [ConnectedSpace (MooreBordism.closedManifold A).carrier] [MonObj A] [ComonObj A]

omit [ComonObj A] in
/-- A class over the unit is connected. -/
theorem hasConnectedSurface_of_underlies_one {x : M ⟶ N} (h : Underlies x η[A]) :
    HasConnectedSurface x := by
  obtain ⟨⟨D, hD, hDc, -⟩, -⟩ := MooreBordism.exists_shape_of_mul_one (A := A)
  exact hasConnectedSurface_of_underlies h D hD.symm

omit [ComonObj A] in
/-- A class over the unit reaches above. -/
theorem reachesAbove_of_underlies_one {x : M ⟶ N} (h : Underlies x η[A]) : ReachesAbove x :=
  (hasConnectedSurface_of_underlies_one h).reachesAbove (nonempty_carrier_of_underlies h.target)

omit [ComonObj A] in
/-- A class over the product is connected. -/
theorem hasConnectedSurface_of_underlies_mul {x : M ⟶ N} (h : Underlies x μ[A]) :
    HasConnectedSurface x := by
  obtain ⟨-, V, hV, hVc, -⟩ := MooreBordism.exists_shape_of_mul_one (A := A)
  let W := V.precomp _
    (MooreBordism.isOrientationPreserving_compDiffeomorph A A).symm_diffeomorph
  have : ConnectedSpace W.carrier := hVc
  refine hasConnectedSurface_of_underlies h W ?_
  rw [← Bord.ofDiffeomorph_comp_homMk, hV]
  exact ((MooreBordism.compIso A A).inv_hom_id_assoc _).symm

omit [ComonObj A] in
/-- A class over the product reaches above. -/
theorem reachesAbove_of_underlies_mul {x : M ⟶ N} (h : Underlies x μ[A]) : ReachesAbove x :=
  (hasConnectedSurface_of_underlies_mul h).reachesAbove (nonempty_carrier_of_underlies h.target)

omit [MonObj A] in
/-- A class over the counit is connected. -/
theorem hasConnectedSurface_of_underlies_counit {x : M ⟶ N} (h : Underlies x ε[A]) :
    HasConnectedSurface x := by
  obtain ⟨⟨D, hD, hDc, -⟩, -⟩ := MooreBordism.exists_shape_of_comul_counit (A := A)
  exact hasConnectedSurface_of_underlies h D hD.symm

omit [MonObj A] in
/-- A class over the coproduct reaches above. -/
theorem reachesAbove_of_underlies_comul {x : M ⟶ N} (h : Underlies x Δ[A]) :
    ReachesAbove x := by
  obtain ⟨-, V, hV, hVc, -⟩ := MooreBordism.exists_shape_of_comul_counit (A := A)
  let W := V.postcomp _ (MooreBordism.isOrientationPreserving_compDiffeomorph A A)
  have : ConnectedSpace W.carrier := hVc
  have hx : HasConnectedSurface x :=
    hasConnectedSurface_of_underlies h W (by
        rw [← Bord.homMk_comp_ofDiffeomorph, hV]
        exact ((Category.assoc _ _ _).trans
          ((congrArg _ (MooreBordism.compIso A A).inv_hom_id).trans (Category.comp_id _))).symm)
  refine hx.reachesAbove ?_
  have : Nonempty (MooreBordism.closedManifold (MooreBordism.comp A A)).carrier :=
    ⟨MooreBordism.compDiffeomorph A A (Sum.inl (Classical.arbitrary _))⟩
  exact nonempty_carrier_of_underlies (A := MooreBordism.comp A A) h.target

/-- A class over the coproduct of the unit reaches above. -/
theorem reachesAbove_of_underlies_one_comul {M N : FramedBordism FramedPoints.empty
    FramedPoints.empty} {x : M ⟶ N} (h : Underlies x (η[A] ≫ Δ[A])) : ReachesAbove x := by
  obtain ⟨R, a, b, rfl, ha, hb⟩ := h.exists_eq_vcomp rfl rfl
  exact (reachesAbove_of_underlies_one ha).comp (reachesAbove_of_underlies_comul hb)

end CobordismLow.FramedTwoCell
