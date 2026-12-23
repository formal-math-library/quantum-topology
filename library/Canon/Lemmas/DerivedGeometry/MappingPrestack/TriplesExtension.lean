import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComposeArrows
import Canon.Lemmas.DerivedGeometry.MappingPrestack.HornContraction

/-!
# Maps out of arrow triples into left fibrations extend along left horns

Over a simplicial set `B`, the triples of a point of `T`, an arrow out of its image in `B` and a
point of `Z` over the end of the arrow lie over the end of the arrow.  If `T` contracts, towards
the source of the interval, into a subobject `A`, and `B` is a quasi-category, then every map over
`B` from the triples of `A` to a left fibration extends to those of `T`.  Left horns are retracts
of such contractions, so the simplicial set of maps out of triples is a left fibration over `B`:
this is the mapping prestack of `Z` and the target.  The same holds relative to the triples whose
end lies in a subcomplex of `Z`.

## Main definitions

* `SSet.ArrowRetraction.arrowTriplesMap`: functoriality of the triples.

## Main results

* `SSet.ArrowRetraction.exists_triples_deformation`
* `SSet.ArrowRetraction.exists_extension_triplesUnion_over_ends_of_horn`
* `SSet.ArrowRetraction.exists_extension_triplesUnion_of_horn`
* `SSet.ArrowRetraction.exists_extension_over_ends_of_horn`
* `SSet.ArrowRetraction.exists_extension_of_horn`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

variable {B T T' T'' Z : SSet.{u}}

/-- The point of a triple. -/
abbrev triplePoint (q : T ⟶ B) (z : Z ⟶ B) : arrowTriples q z ⟶ T :=
  pullback.fst _ _ ≫ pullback.fst _ _

/-- The arrow of a triple. -/
abbrev tripleArrow (q : T ⟶ B) (z : Z ⟶ B) : arrowTriples q z ⟶ (ihom Δ[1]).obj B :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- The point over the end of the arrow of a triple. -/
abbrev tripleEnd (q : T ⟶ B) (z : Z ⟶ B) : arrowTriples q z ⟶ Z :=
  pullback.snd _ _

/-- Maps into triples are determined by their three components. -/
theorem triples_ext {S : SSet.{u}} {q : T ⟶ B} {z : Z ⟶ B} {a b : S ⟶ arrowTriples q z}
    (h₁ : a ≫ triplePoint q z = b ≫ triplePoint q z)
    (h₂ : a ≫ tripleArrow q z = b ≫ tripleArrow q z)
    (h₃ : a ≫ tripleEnd q z = b ≫ tripleEnd q z) : a = b :=
  pullback.hom_ext (pullback.hom_ext (by simpa only [Category.assoc] using h₁)
    (by simpa only [Category.assoc] using h₂)) h₃

/-- A map into triples from its three components. -/
def triplesLift {S : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B) (a : S ⟶ T)
    (g : S ⟶ (ihom Δ[1]).obj B) (w : S ⟶ Z) (h₁ : a ≫ q = g ≫ source B)
    (h₂ : g ≫ target B = w ≫ z) : S ⟶ arrowTriples q z :=
  pullback.lift (pullback.lift a g h₁) w (by rw [pullback.lift_snd_assoc, h₂])

/-- The point of a map into triples. -/
@[reassoc]
theorem triplesLift_point {S : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B) (a : S ⟶ T)
    (g : S ⟶ (ihom Δ[1]).obj B) (w : S ⟶ Z) (h₁ : a ≫ q = g ≫ source B)
    (h₂ : g ≫ target B = w ≫ z) : triplesLift q z a g w h₁ h₂ ≫ triplePoint q z = a := by
  rw [triplesLift, pullback.lift_fst_assoc, pullback.lift_fst]

/-- The arrow of a map into triples. -/
@[reassoc]
theorem triplesLift_arrow {S : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B) (a : S ⟶ T)
    (g : S ⟶ (ihom Δ[1]).obj B) (w : S ⟶ Z) (h₁ : a ≫ q = g ≫ source B)
    (h₂ : g ≫ target B = w ≫ z) : triplesLift q z a g w h₁ h₂ ≫ tripleArrow q z = g := by
  rw [triplesLift, pullback.lift_fst_assoc, pullback.lift_snd]

/-- The end of a map into triples. -/
@[reassoc]
theorem triplesLift_end {S : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B) (a : S ⟶ T)
    (g : S ⟶ (ihom Δ[1]).obj B) (w : S ⟶ Z) (h₁ : a ≫ q = g ≫ source B)
    (h₂ : g ≫ target B = w ≫ z) : triplesLift q z a g w h₁ h₂ ≫ tripleEnd q z = w := by
  rw [triplesLift, tripleEnd, pullback.lift_snd]

/-- The arrow of a triple starts at the image of its point. -/
theorem triplePoint_comp (q : T ⟶ B) (z : Z ⟶ B) :
    triplePoint q z ≫ q = tripleArrow q z ≫ source B := by
  simp only [Category.assoc, pullback.condition]

/-- The arrow of a triple ends at the base point of the triple. -/
theorem tripleArrow_comp (q : T ⟶ B) (z : Z ⟶ B) :
    tripleArrow q z ≫ target B = tripleEnd q z ≫ z := by
  simp only [Category.assoc]
  exact pullback.condition

/-- Triples are functorial in the simplicial set over the base. -/
def arrowTriplesMap (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q') (z : Z ⟶ B) :
    arrowTriples q' z ⟶ arrowTriples q z :=
  triplesLift q z (triplePoint q' z ≫ k) (tripleArrow q' z) (tripleEnd q' z)
    (by rw [Category.assoc, hk]; exact triplePoint_comp q' z) (tripleArrow_comp q' z)

/-- The functoriality is over the base. -/
theorem arrowTriplesMap_hom (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) : arrowTriplesMap k hk z ≫ arrowTriples.hom q z = arrowTriples.hom q' z :=
  triplesLift_end_assoc _ _ _ _ _ _ _ _

/-- The point of an image triple. -/
theorem arrowTriplesMap_point (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) : arrowTriplesMap k hk z ≫ triplePoint q z = triplePoint q' z ≫ k :=
  triplesLift_point _ _ _ _ _ _ _

/-- The arrow of an image triple. -/
theorem arrowTriplesMap_arrow (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) : arrowTriplesMap k hk z ≫ tripleArrow q z = tripleArrow q' z :=
  triplesLift_arrow _ _ _ _ _ _ _

/-- The end of an image triple. -/
theorem arrowTriplesMap_end (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) : arrowTriplesMap k hk z ≫ tripleEnd q z = tripleEnd q' z :=
  triplesLift_end _ _ _ _ _ _ _

/-- The functoriality respects composition. -/
theorem arrowTriplesMap_comp (k' : T'' ⟶ T') (k : T' ⟶ T) {q'' : T'' ⟶ B} {q' : T' ⟶ B}
    {q : T ⟶ B} (hk' : k' ≫ q' = q'') (hk : k ≫ q = q') (z : Z ⟶ B) :
    arrowTriplesMap k' hk' z ≫ arrowTriplesMap k hk z =
      arrowTriplesMap (k' ≫ k) (by rw [Category.assoc, hk, hk']) z := by
  apply triples_ext <;>
    simp only [arrowTriplesMap, Category.assoc, triplesLift_point, triplesLift_arrow,
      triplesLift_end, triplesLift_point_assoc]

/-- The functoriality respects identities. -/
theorem arrowTriplesMap_id {q : T ⟶ B} (k : T ⟶ T) (hk : k ≫ q = q) (h : k = 𝟙 T) (z : Z ⟶ B) :
    arrowTriplesMap k hk z = 𝟙 _ := by
  subst h
  apply triples_ext <;>
    simp only [arrowTriplesMap, triplesLift_point, triplesLift_arrow, triplesLift_end,
      Category.id_comp, Category.comp_id]

/-- The triples of a subobject form a subobject. -/
theorem mono_arrowTriplesMap (k : T' ⟶ T) [Mono k] {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) : Mono (arrowTriplesMap k hk z) := by
  refine ⟨fun a b h ↦ triples_ext ((cancel_mono k).1 ?_) ?_ ?_⟩
  · simpa only [arrowTriplesMap, Category.assoc, triplesLift_point] using h =≫ triplePoint q z
  · simpa only [arrowTriplesMap, Category.assoc, triplesLift_arrow] using h =≫ tripleArrow q z
  · simpa only [arrowTriplesMap, Category.assoc, triplesLift_end] using h =≫ tripleEnd q z

/-- Maps into a left fibration extend along a subcomplex into which the source contracts over the
base, towards the start of the interval. -/
theorem exists_extension_of_vertical_contraction {Y W : SSet.{u}} {p : W ⟶ B}
    (hp : leftFibrations p) (π : Y ⟶ B) (M : Y.Subcomplex) (h : Y ⊗ Δ[1] ⟶ Y)
    (hπ : h ≫ π = fst _ _ ≫ π) (h₁ : ι₁ ≫ h = 𝟙 Y) (h₀ : Subcomplex.range (ι₀ ≫ h) ≤ M)
    (hM : Subcomplex.range (M.ι ▷ Δ[1] ≫ h) ≤ M) (v : (M : SSet.{u}) ⟶ W)
    (hv : v ≫ p = M.ι ≫ π) : ∃ w : Y ⟶ W, w ≫ p = π ∧ M.ι ≫ w = v := by
  let f₀ : Y ⟶ (M : SSet.{u}) := Subcomplex.lift (ι₀ ≫ h) h₀
  let g : (M : SSet.{u}) ⊗ Δ[1] ⟶ M := Subcomplex.lift (M.ι ▷ Δ[1] ≫ h) hM
  have hf₀ : f₀ ≫ M.ι = ι₀ ≫ h := Subcomplex.lift_ι _ _
  have hg : g ≫ M.ι = M.ι ▷ Δ[1] ≫ h := Subcomplex.lift_ι _ _
  have e₀ : M.ι ≫ f₀ = ι₀ ≫ g := by
    rw [← cancel_mono M.ι, Category.assoc, Category.assoc, hf₀, hg, ι₀_comp_assoc]
  have e₁ : ι₁ ≫ g = 𝟙 _ := by
    rw [← cancel_mono M.ι, Category.assoc, hg, ι₁_comp_assoc, h₁, Category.comp_id,
      Category.id_comp]
  obtain ⟨L, hL, hLm, -⟩ := hp.exists_homotopy_lift M.ι (fst _ _ ≫ π) (g ≫ v) (f₀ ≫ v)
    (by rw [Category.assoc, hv, reassoc_of% hg, hπ])
    (by rw [Category.assoc, hv, reassoc_of% hf₀, hπ, ι₀_fst_assoc])
    (by rw [← Category.assoc, e₀, Category.assoc])
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hL, ι₁_fst_assoc], ?_⟩
  rw [← ι₁_comp_assoc, hLm, reassoc_of% e₁]

/-- **A contraction of the points contracts the triples.** A homotopy of `T` that ends at the
identity is covered by one of the triples that fixes their ends, the arrows being composed with
the tracks of the points. -/
theorem exists_triples_deformation [Quasicategory B] (q : T ⟶ B) (z : Z ⟶ B)
    (D : T ⊗ Δ[1] ⟶ T) (hD₁ : ι₁ ≫ D = 𝟙 T) :
    ∃ h : arrowTriples q z ⊗ Δ[1] ⟶ arrowTriples q z, ι₁ ≫ h = 𝟙 _ ∧
      h ≫ triplePoint q z = triplePoint q z ▷ Δ[1] ≫ D ∧
      h ≫ tripleEnd q z = fst _ _ ≫ tripleEnd q z := by
  obtain ⟨x, hx⟩ : ∃ x, x = triplePoint q z := ⟨_, rfl⟩
  obtain ⟨g, hg₀⟩ : ∃ g, g = tripleArrow q z := ⟨_, rfl⟩
  obtain ⟨w, hw₀⟩ : ∃ w, w = tripleEnd q z := ⟨_, rfl⟩
  have hg : x ≫ q = g ≫ source B := hx ▸ hg₀ ▸ triplePoint_comp q z
  have hw : g ≫ target B = w ≫ z := hg₀ ▸ hw₀ ▸ tripleArrow_comp q z
  -- the arrows from the moving point to the point
  let γ := toArrows (x ▷ Δ[1] ≫ D ≫ q)
  have hγ₁ : γ ≫ target B = x ≫ q := by
    rw [comp_target, toHomotopy_toArrows, ← Category.assoc, ι₁_comp, Category.assoc,
      reassoc_of% hD₁]
  have : Mono (ι₁ : arrowTriples q z ⟶ arrowTriples q z ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst _)
  obtain ⟨g', hg's, hg't, hg'₁⟩ := exists_comp (ι₁ : arrowTriples q z ⟶ _ ⊗ Δ[1]) (shrink γ)
    (fst _ _ ≫ g) (by rw [shrink_target, hγ₁, hg, Category.assoc])
    (by
      rw [ι₁_shrink, hγ₁, hg]
      simp only [Category.assoc, ι₁_fst_assoc])
  have hg's' : g' ≫ source B = x ▷ Δ[1] ≫ D ≫ q := by
    rw [hg's, shrink_source, toHomotopy_toArrows]
  have hg't' : g' ≫ target B = fst _ _ ≫ w ≫ z := by
    rw [hg't, Category.assoc, hw]
  have hg'₁' : ι₁ ≫ g' = g := by rw [hg'₁, ι₁_fst_assoc]
  refine ⟨triplesLift q z (x ▷ Δ[1] ≫ D) g' (fst _ _ ≫ w) (by rw [Category.assoc, hg's'])
    (by rw [hg't', Category.assoc]), triples_ext ?_ ?_ ?_, ?_, ?_⟩
  · rw [Category.assoc, triplesLift_point, Category.id_comp, ι₁_comp_assoc, hD₁, Category.comp_id,
      hx]
  · rw [Category.assoc, triplesLift_arrow, Category.id_comp, hg'₁', hg₀]
  · rw [Category.assoc, triplesLift_end, Category.id_comp, ι₁_fst_assoc, hw₀]
  · rw [triplesLift_point, hx]
  · rw [triplesLift_end, hw₀]

/-- The triples whose point lies in `C` or whose end lies in `Z'`. -/
abbrev triplesUnion (q : T ⟶ B) (z : Z ⟶ B) (C : T.Subcomplex) (Z' : Z.Subcomplex) :
    (arrowTriples q z).Subcomplex :=
  C.preimage (triplePoint q z) ⊔ Z'.preimage (tripleEnd q z)

/-- **The left horn case, relative to a subcomplex of the ends.** Maps to a left fibration, over
`Z`, from the triples of a simplex whose point lies in a left horn or whose end lies in `Z'`
extend to all triples. -/
theorem exists_extension_triplesUnion_over_ends_of_horn [Quasicategory B] {W : SSet.{u}}
    {p : W ⟶ Z} (hp : leftFibrations p) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (z : Z ⟶ B) (Z' : Z.Subcomplex)
    (a : (triplesUnion σ z Λ[n + 1, k] Z' : SSet.{u}) ⟶ W)
    (ha : a ≫ p = (triplesUnion σ z Λ[n + 1, k] Z').ι ≫ tripleEnd σ z) :
    ∃ w : arrowTriples σ z ⟶ W, w ≫ p = tripleEnd σ z ∧
      (triplesUnion σ z Λ[n + 1, k] Z').ι ≫ w = a := by
  obtain ⟨E, r, D, hr₁, hrE, hCE, hD₁, hD₀, hDE⟩ := exists_horn_contraction.{u} k hk
  let τ := r ≫ σ
  let M := triplesUnion τ z E Z'
  let M₀ := triplesUnion σ z Λ[n + 1, k] Z'
  obtain ⟨h, h₁, hpt, hend⟩ := exists_triples_deformation τ z D hD₁
  -- restriction along the retraction and along the final end
  let R := arrowTriplesMap r (q := σ) (q' := τ) rfl z
  let J := arrowTriplesMap ι₁ (q := τ) (q' := σ)
    (by rw [← Category.assoc, hr₁, Category.id_comp]) z
  have hJR : J ≫ R = 𝟙 _ := (arrowTriplesMap_comp _ _ _ _ _).trans (arrowTriplesMap_id _ _ hr₁ _)
  have hR : M ≤ M₀.preimage R := by
    rintro d y (hy | hy)
    · refine Or.inl ?_
      change (triplePoint σ z).app d (R.app d y) ∈
        (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
      rw [← NatTrans.comp_app_apply, arrowTriplesMap_point, NatTrans.comp_app_apply]
      exact hrE d hy
    · refine Or.inr ?_
      change (tripleEnd σ z).app d (R.app d y) ∈ Z'.obj d
      rw [← NatTrans.comp_app_apply, arrowTriplesMap_end]
      exact hy
  have hJ : M₀ ≤ M.preimage J := by
    rintro d y (hy | hy)
    · refine Or.inl ?_
      change (triplePoint τ z).app d (J.app d y) ∈ E.obj d
      rw [← NatTrans.comp_app_apply, arrowTriplesMap_point, NatTrans.comp_app_apply]
      exact hCE d hy
    · refine Or.inr ?_
      change (tripleEnd τ z).app d (J.app d y) ∈ Z'.obj d
      rw [← NatTrans.comp_app_apply, arrowTriplesMap_end]
      exact hy
  let R' : (M : SSet.{u}) ⟶ M₀ := Subcomplex.lift (M.ι ≫ R) (by
    rintro d _ ⟨y, rfl⟩
    exact hR d y.2)
  let J' : (M₀ : SSet.{u}) ⟶ M := Subcomplex.lift (M₀.ι ≫ J) (by
    rintro d _ ⟨y, rfl⟩
    exact hJ d y.2)
  have hR' : R' ≫ M₀.ι = M.ι ≫ R := Subcomplex.lift_ι _ _
  have hJ' : J' ≫ M.ι = M₀.ι ≫ J := Subcomplex.lift_ι _ _
  have hJR' : J' ≫ R' = 𝟙 _ := by
    rw [← cancel_mono M₀.ι, Category.assoc, hR', reassoc_of% hJ', hJR, Category.comp_id,
      Category.id_comp]
  have h₀ : Subcomplex.range (ι₀ ≫ h) ≤ M := by
    rintro d _ ⟨y, rfl⟩
    refine Or.inl ?_
    change (triplePoint τ z).app d (h.app d (ι₀.app d y)) ∈ E.obj d
    rw [← NatTrans.comp_app_apply h, hpt, ← NatTrans.comp_app_apply ι₀, ι₀_comp_assoc,
      NatTrans.comp_app_apply]
    exact hD₀ d ⟨_, rfl⟩
  have hM : Subcomplex.range (M.ι ▷ Δ[1] ≫ h) ≤ M := by
    rintro d _ ⟨⟨⟨y, hy⟩, t⟩, rfl⟩
    obtain hy' | hy' := hy
    · refine Or.inl ?_
      change (triplePoint τ z).app d (h.app d (y, t)) ∈ E.obj d
      exact (congrArg (· ∈ E.obj d) (ConcreteCategory.congr_hom (NatTrans.congr_app hpt d)
        ((y, t) : (arrowTriples τ z ⊗ Δ[1]).obj d))).mpr (hDE d ⟨(⟨_, hy'⟩, t), rfl⟩)
    · refine Or.inr ?_
      change (tripleEnd τ z).app d (h.app d (y, t)) ∈ Z'.obj d
      exact (congrArg (· ∈ Z'.obj d) (ConcreteCategory.congr_hom (NatTrans.congr_app hend d)
        ((y, t) : (arrowTriples τ z ⊗ Δ[1]).obj d))).mpr hy'
  obtain ⟨w, hw, hwm⟩ := exists_extension_of_vertical_contraction hp (tripleEnd τ z) M h
    hend h₁ h₀ hM (R' ≫ a) (by rw [Category.assoc, ha, reassoc_of% hR', arrowTriplesMap_end])
  refine ⟨J ≫ w, by rw [Category.assoc, hw, arrowTriplesMap_end], ?_⟩
  rw [← reassoc_of% hJ', hwm, reassoc_of% hJR']

/-- Maps to a left fibration, over `B`, from the triples of a simplex whose point lies in a left
horn or whose end lies in `Z'` extend to all triples. -/
theorem exists_extension_triplesUnion_of_horn [Quasicategory B] {W : SSet.{u}} {p : W ⟶ B}
    (hp : leftFibrations p) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (z : Z ⟶ B) (Z' : Z.Subcomplex)
    (a : (triplesUnion σ z Λ[n + 1, k] Z' : SSet.{u}) ⟶ W)
    (ha : a ≫ p = (triplesUnion σ z Λ[n + 1, k] Z').ι ≫ arrowTriples.hom σ z) :
    ∃ w : arrowTriples σ z ⟶ W, w ≫ p = arrowTriples.hom σ z ∧
      (triplesUnion σ z Λ[n + 1, k] Z').ι ≫ w = a := by
  obtain ⟨w, hw, hwa⟩ := exists_extension_triplesUnion_over_ends_of_horn
    (p := pullback.snd p z) (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p z) hp) k hk σ z Z'
    (pullback.lift a ((triplesUnion σ z Λ[n + 1, k] Z').ι ≫ tripleEnd σ z)
      (ha.trans (Category.assoc _ _ _).symm)) (pullback.lift_snd _ _ _)
  exact ⟨w ≫ pullback.fst p z, by rw [Category.assoc, pullback.condition, reassoc_of% hw],
    by rw [reassoc_of% hwa, pullback.lift_fst]⟩

/-- **The left horn case, over the ends.** Maps over `Z` from the triples of a left horn to a left fibration
extend to those of the simplex. -/
theorem exists_extension_over_ends_of_horn [Quasicategory B] {W : SSet.{u}} {p : W ⟶ Z}
    (hp : leftFibrations p) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (z : Z ⟶ B)
    (a : arrowTriples ((Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ) z ⟶ W)
    (ha : a ≫ p = tripleEnd _ z) :
    ∃ w : arrowTriples σ z ⟶ W, w ≫ p = tripleEnd σ z ∧
      arrowTriplesMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι rfl z ≫ w = a := by
  let C : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let M₀ := triplesUnion σ z C ⊥
  let pt : (M₀ : SSet.{u}) ⟶ C := Subcomplex.lift (M₀.ι ≫ triplePoint σ z) (by
    rintro d _ ⟨⟨y, hy | hy⟩, rfl⟩
    · exact hy
    · exact hy.elim)
  have hpt : pt ≫ C.ι = M₀.ι ≫ triplePoint σ z := Subcomplex.lift_ι _ _
  let φ : (M₀ : SSet.{u}) ⟶ arrowTriples (C.ι ≫ σ) z :=
    triplesLift _ z pt (M₀.ι ≫ tripleArrow σ z) (M₀.ι ≫ tripleEnd σ z)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) hpt).trans ((Category.assoc _ _ _).trans
        ((congrArg (M₀.ι ≫ ·) (triplePoint_comp σ z)).trans (Category.assoc _ _ _).symm))))
      ((Category.assoc _ _ _).trans ((congrArg (M₀.ι ≫ ·) (tripleArrow_comp σ z)).trans
        (Category.assoc _ _ _).symm))
  obtain ⟨w, hw, hwa⟩ := exists_extension_triplesUnion_over_ends_of_horn hp k hk σ z ⊥ (φ ≫ a) (by
    rw [Category.assoc, ha]
    exact triplesLift_end _ _ _ _ _ _ _)
  refine ⟨w, hw, ?_⟩
  let ψ : arrowTriples (C.ι ≫ σ) z ⟶ (M₀ : SSet.{u}) :=
    Subcomplex.lift (arrowTriplesMap C.ι (q := σ) rfl z) (by
      rintro d _ ⟨y, rfl⟩
      refine Or.inl ?_
      change (triplePoint σ z).app d ((arrowTriplesMap C.ι (q := σ) rfl z).app d y) ∈ C.obj d
      rw [← NatTrans.comp_app_apply, arrowTriplesMap_point, NatTrans.comp_app_apply]
      exact ((triplePoint (C.ι ≫ σ) z).app d y).2)
  have hψ : ψ ≫ M₀.ι = arrowTriplesMap C.ι (q := σ) rfl z := Subcomplex.lift_ι _ _
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, ← cancel_mono C.ι, Category.assoc, hpt,
        reassoc_of% hψ, arrowTriplesMap_point, Category.id_comp]
    · rw [Category.assoc, triplesLift_arrow, reassoc_of% hψ, arrowTriplesMap_arrow,
        Category.id_comp]
    · rw [Category.assoc, triplesLift_end, reassoc_of% hψ, arrowTriplesMap_end, Category.id_comp]
  rw [← hψ, Category.assoc, hwa, reassoc_of% hψφ]

/-- **The left horn case.** Maps over `B` from the triples of a left horn to a left fibration
extend to those of the simplex. -/
theorem exists_extension_of_horn [Quasicategory B] {W : SSet.{u}} {p : W ⟶ B}
    (hp : leftFibrations p) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) (z : Z ⟶ B)
    (a : arrowTriples ((Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ) z ⟶ W)
    (ha : a ≫ p = arrowTriples.hom _ z) :
    ∃ w : arrowTriples σ z ⟶ W, w ≫ p = arrowTriples.hom σ z ∧
      arrowTriplesMap (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι rfl z ≫ w = a := by
  obtain ⟨w, hw, hwa⟩ := exists_extension_over_ends_of_horn (p := pullback.snd p z)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p z) hp) k hk σ z
    (pullback.lift a (tripleEnd _ z) ha) (pullback.lift_snd _ _ _)
  exact ⟨w ≫ pullback.fst p z, by rw [Category.assoc, pullback.condition, reassoc_of% hw],
    by rw [reassoc_of% hwa, pullback.lift_fst]⟩

end SSet.ArrowRetraction
