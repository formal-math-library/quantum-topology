/-
The skein categories of discs of a surface and of disjoint unions of discs.
-/
import Canon.Bridge.Proofs.SkeinHomology.UnionProducts
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Universal
import Canon.Lemmas.RibbonGraph.Surface.OpenSurface
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints

/-!
# Skein categories of discs

Points and coupons at an embedded plane give an equivalence of the coefficients with the skein
category of its range, as soon as they do so for the plane itself. For finitely many disjoint
embedded planes, whose closures may meet, juxtaposition over their ranges is universal: seen as a
surface of its own, their union has pieces that are closed. Hence the free cocompletion of the
skein category of a union of discs is universal among functors of several variables on the free
cocompletions of the coefficients, through points and coupons at the discs.

## Main results

* `RibbonGraphB.SkeinCat.isEquivalence_pointCouponAt`: the skein category of a disc.
* `RibbonGraphB.SkeinCat.exists_extension_juxtaposeFamily_of_cover`: juxtaposition over disjoint
  pieces covering an open subset is universal.
* `RibbonGraphB.SkeinCat.exists_isUniversal_pointsOf`: the free cocompletion at a union of discs.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace
open FactorizationHomology.Bridge
open scoped Manifold ContDiff

universe w v u u' v'

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- **The skein category of a disc.** If points and coupons identify the coefficients with the
skein category of the plane, they identify them with that of the range of an embedded plane. -/
theorem isEquivalence_pointCouponAt (hθ : TensorCat.IsRibbon θ)
    (h : (pointCoupon k θ hθ).IsEquivalence) (φ : PlaneEmbedding M) :
    (pointCouponAt k θ hθ φ le_rfl).IsEquivalence := by
  have : (induced k θ φ.toFun (U := ⊤) (V := φ.range) (fun p _ => φ.mem_range p) φ.injective.injOn
      (fun p _ => φ.det_pos p) : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C) ⥤ _).IsEquivalence :=
    isEquivalence_induced φ.contMDiff φ.injective φ.det_pos k θ hθ _
      fun q ⟨p, hp⟩ => ⟨p, trivial, hp⟩
  exact Functor.isEquivalence_trans _ _

/-- Points and coupons at an embedded plane are additive. -/
theorem additive_pointCouponAt (hθ : TensorCat.IsRibbon θ) (φ : PlaneEmbedding M) {W : Opens M}
    (hW : φ.range ≤ W) : (pointCouponAt k θ hθ φ hW).Additive := by
  have : (pointCoupon k θ hθ).Additive := ⟨fun {V W f g} => by
    simpa using pointCoupon_map_smul_add k θ hθ (1 : k) f g⟩
  have := induced_additive k θ φ.toFun φ.contMDiff φ.injective φ.det_pos (C := C)
    (fun p (_ : p ∈ (⊤ : Opens (ℝ × ℝ))) => hW (φ.mem_range p))
  exact inferInstanceAs ((_ ⋙ _ : C ⥤ SkeinCat k θ W).Additive)

/-- Points and coupons at an embedded plane commute with multiples. -/
theorem linear_pointCouponAt (hθ : TensorCat.IsRibbon θ) (φ : PlaneEmbedding M) {W : Opens M}
    (hW : φ.range ≤ W) :
    haveI := additive_pointCouponAt k θ hθ φ hW
    (pointCouponAt k θ hθ φ hW).Linear k := by
  have := additive_pointCouponAt k θ hθ φ hW
  have hp : (pointCoupon k θ hθ).Additive := ⟨fun {V W f g} => by
    simpa using pointCoupon_map_smul_add k θ hθ (1 : k) f g⟩
  refine ⟨fun {X Y} f r => ?_⟩
  show (induced k θ φ.toFun _ _ _).map ((pointCoupon k θ hθ).map (r • f)) = _
  rw [show (pointCoupon k θ hθ).map (r • f) = r • (pointCoupon k θ hθ).map f by
    simpa using pointCoupon_map_smul_add k θ hθ r f (0 : X ⟶ Y),
    induced_map_smul k θ φ.toFun φ.contMDiff φ.injective φ.det_pos]
  rfl

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E] {n : ℕ}
  {V : Fin n → Opens M} {U : Opens M} (hle : ∀ i, V i ≤ U)
  (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))

/-- **Juxtaposition over disjoint pieces is universal**, whether their closures meet or not: in
the union, as a surface of its own, each piece is closed. -/
theorem exists_extension_juxtaposeFamily_of_cover (hθ : TensorCat.IsRibbon θ)
    (hU : (U : Set M) ⊆ ⋃ i, (V i : Set M)) {G : (∀ i, SkeinCat k θ (V i) (C := C)) ⥤ E}
    (hG : G.IsSlotwiseLinear k) :
    ∃ (Φ : SkeinCat k θ U ⥤ E) (_ : Φ.Additive), Φ.Linear k ∧
      Nonempty (juxtaposeFamily k θ hle hdisj ⋙ Φ ≅ G) := by
  let V' : Fin n → Opens U := fun i =>
    ⟨Subtype.val ⁻¹' (V i : Set M), (V i).2.preimage continuous_subtype_val⟩
  have hdisj' : Pairwise fun i j => Disjoint (V' i : Set U) (V' j) :=
    fun i j hij => (hdisj hij).preimage _
  have hU' : ((⊤ : Opens U) : Set U) ⊆ ⋃ i, (V' i : Set U) := fun x _ => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU x.2)
    exact mem_iUnion.2 ⟨i, hi⟩
  have hclosed : ∀ i, IsClosed (V' i : Set U) := fun i => by
    have h : (V' i : Set U) = (⋃ (j) (_ : j ≠ i), (V' j : Set U))ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      refine ⟨fun hx j hj hxj => disjoint_left.1 (hdisj' hj) hxj hx, fun hx => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hU' (mem_univ x))
      rcases eq_or_ne j i with rfl | hji
      · exact hj
      · exact (hx j hji hj).elim
    rw [h]
    exact (isOpen_iUnion fun j => isOpen_iUnion fun _ => (V' j).2).isClosed_compl
  have hcl : Pairwise fun i j => Disjoint (closure (V' i : Set U)) (closure (V' j)) :=
    fun i j hij => by simpa only [(hclosed _).closure_eq] using hdisj' hij
  have hd : ∀ p : U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → M) p :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det := det_mfderiv_subtypeVal_pos U
  let I (i : Fin n) : SkeinCat k θ (V' i) (C := C) ⥤ SkeinCat k θ (V i) :=
    induced k θ (Subtype.val : U → M) (fun _ hp => hp) Subtype.val_injective.injOn fun p _ => hd p
  have hI : ∀ i, (I i).IsEquivalence := fun i =>
    isEquivalence_induced contMDiff_subtype_val Subtype.val_injective hd k θ hθ (fun _ hp => hp)
      fun q hq => ⟨⟨q, hle i hq⟩, hq, rfl⟩
  have hIa : ∀ i, (I i).Additive := fun i => induced_additive k θ (Subtype.val : U → M)
    contMDiff_subtype_val Subtype.val_injective hd _
  have hIl : ∀ i, (I i).Linear k := fun i => ⟨fun {_ _} f r =>
    induced_map_smul k θ (Subtype.val : U → M) contMDiff_subtype_val Subtype.val_injective hd _
      r f⟩
  let J : SkeinCat k θ (⊤ : Opens U) (C := C) ⥤ SkeinCat k θ U :=
    induced k θ (Subtype.val : U → M) (fun p _ => p.2) Subtype.val_injective.injOn fun p _ => hd p
  have hJ : J.IsEquivalence := isEquivalence_induced_subtypeVal U k θ hθ
  have hJa : J.Additive := induced_additive k θ (Subtype.val : U → M) contMDiff_subtype_val
    Subtype.val_injective hd _
  have hJl : J.Linear k := ⟨fun {_ _} f r =>
    induced_map_smul k θ (Subtype.val : U → M) contMDiff_subtype_val Subtype.val_injective hd _
      r f⟩
  have : ∀ i, (I i).asEquivalence.functor.Additive := hIa
  obtain ⟨Φ, hΦa, hΦl, ⟨e⟩⟩ := exists_extension_juxtaposeFamily (fun _ => le_top) hdisj' hU' k θ
    hcl hθ (G := Functor.pi I ⋙ G) (isMultilinear_pi_comp hG I)
  have : J.asEquivalence.functor.Additive := hJa
  have hJi : J.inv.Additive := J.asEquivalence.inverse_additive
  have : J.asEquivalence.functor.Linear k := hJl
  have hJil : J.inv.Linear k := J.asEquivalence.inverseLinear k
  refine ⟨J.inv ⋙ Φ, inferInstance, inferInstance, ?_⟩
  let P : (∀ i, SkeinCat k θ (V' i) (C := C)) ≌ ∀ i, SkeinCat k θ (V i) :=
    CategoryTheory.Equivalence.pi fun i => (I i).asEquivalence
  refine ⟨((Functor.whiskeringLeft _ _ E).obj P.functor).preimageIso ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫
    eqToIso (congrArg (· ⋙ J.inv ⋙ Φ) (juxtaposeFamily_comp_induced k θ (fun _ => le_top) hdisj'
      hle hdisj (Subtype.val : U → M) contMDiff_subtype_val Subtype.val_injective hd
      (fun _ _ hp => hp) (fun p _ => p.2)).symm) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (J.asEquivalence.funInvIdAssoc Φ) ≪≫ e

end SkeinCat

namespace SkeinCat

variable {A : Type w} [SmallCategory A] [MonoidalCategory A] [RightRigidCategory A]
  [BraidedCategory A] [Preadditive A] (k : Type w) [CommRing k] [Linear k A]
  [MonoidalPreadditive A] [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {n : ℕ} {φ : Fin n → PlaneEmbedding M}
  {U : Opens M}

/-- **The free cocompletion at a union of discs.** If points and coupons identify the coefficients
with the skein category of the plane, then at disjoint embedded planes covering an open subset
they make the free cocompletion of its skein category universal among functors of several
variables on the free cocompletions of the coefficients. -/
theorem exists_isUniversal_pointsOf (h : (pointCoupon k θ hθ).IsEquivalence)
    (hφ : PlaneEmbedding.PairwiseDisjoint φ) (hle : ∀ i, (φ i).range ≤ U)
    (hU : (U : Set M) ⊆ ⋃ i, ((φ i).range : Set M)) :
    ∃ T : (∀ _ : Fin n, (leftModulePr k A).carrier) ⥤ (leftModulePr k (SkeinCat k θ U)).carrier,
      IsUniversal (freeTests k fun _ : Fin n => A) (idTests (leftModulePr k (SkeinCat k θ U))) T ∧
        Nonempty (piYoneda k (fun _ : Fin n => A) ⋙ T ≅ pointsOf k θ hθ hφ hle ⋙
          (Linear.yonedaModule k (SkeinCat k θ U) :
            SkeinCat k θ U ⥤ (leftModulePr k (SkeinCat k θ U)).carrier)) := by
  have : ∀ i, (pointCouponAt k θ hθ (φ i) le_rfl).Additive := fun i =>
    additive_pointCouponAt k θ hθ _ _
  have : ∀ i, (pointCouponAt k θ hθ (φ i) le_rfl).Linear k := fun i =>
    linear_pointCouponAt k θ hθ _ _
  have : ∀ i, (pointCouponAt k θ hθ (φ i) le_rfl).IsEquivalence := fun i =>
    isEquivalence_pointCouponAt k θ hθ h (φ i)
  refine exists_isUniversal_leftModule_pi (isMultilinear_juxtaposeFamily k θ hle hφ)
    (fun {D} G G' _ _ _ _ => ?_) (fun {D} F hF => ?_) fun i => pointCouponAt k θ hθ (φ i) le_rfl
  · refine (Function.bijective_iff_existsUnique _).2 fun α => ?_
    obtain ⟨β, hβ, huniq⟩ := existsUnique_natTrans_juxtaposeFamily hle hφ hU k θ G G' α
    exact ⟨β, NatTrans.ext (funext hβ), fun β' h => huniq β' fun P => congr_app h P⟩
  · obtain ⟨Φ, ha, hl, hi⟩ := exists_extension_juxtaposeFamily_of_cover k θ hle hφ hθ hU hF
    exact ⟨Φ, ha, hl, hi⟩

end SkeinCat

end RibbonGraphB

end
