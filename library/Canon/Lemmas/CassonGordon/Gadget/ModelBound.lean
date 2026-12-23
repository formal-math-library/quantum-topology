/-
The bound of an ended free manifold with a filling.
-/
import Canon.Lemmas.CassonGordon.Gadget.EndedManifold
import Canon.Lemmas.CassonGordon.Gadget.Equation
import Canon.Lemmas.CassonGordon.Gadget.CapEnd
import Canon.Lemmas.CassonGordon.Model.FamilyGluing
import Canon.Lemmas.CassonGordon.Pairing.Copies
import Canon.Lemmas.CassonGordon.Pairing.CornerPair
import Canon.Lemmas.CassonGordon.SliceBound.CoverFillingMatch

/-!
# The bound of an ended manifold with a filling

`R` copies of a free manifold with three legs and an end are closed up by `R` copies of a filling
of the end, each matched in orientation, and, at the tips of the legs of order `N ≠ 1`, by caps,
each of which takes `N ^ 2` tips.  For `R = (∏ N) ^ 2` the numbers fit, so that the equation of the
closed model bounds the defect of the manifold and the terms of the caps as the filling is bounded.

## Main results

* `CassonGordon.Leg.weightDefect_range_cap`: the defect of a cap in a closed space.
* `CassonGordon.EndedManifold.abs_add_capTerms_le`: the bound.
-/

open Set Function Filter Topology Manifold AlgebraicTopology MonoidAlgebra LinearMap.BilinForm
  PretzelColour
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace CassonGordon

open Knot.CassonGordon

namespace Leg

variable {G : Type} [CommGroup G] (L : Leg G) [Fact (1 < L.order)]

/-- The group keeps the orientation of the cap. -/
theorem mapsOrientation_smul_capOrientation (g : G) :
    MapsOrientation ((Homeomorph.smul g : L.Cap ≃ₜ L.Cap) : C(L.Cap, L.Cap)) L.capOrientation
      L.capOrientation :=
  mapsOrientation_smul_inducedOrientation L.isOrientation_punctured L.mapsOrientation_smul_punctured g

/-- The cap is σ-compact. -/
theorem sigmaCompactSpace_cap [Finite G] : SigmaCompactSpace L.Cap := by
  have : SecondCountableTopology L.Square :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
  have : SigmaCompactSpace L.squareCorners.Punctured :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  refine isSigmaCompact_univ_iff.1 ?_
  rw [show (univ : Set L.Cap) = ⋃ g : G, range (inducedClass L.char g) from
    (eq_univ_of_forall fun q => by
      obtain ⟨g, y, rfl⟩ := exists_inducedClass_eq q
      exact mem_iUnion.2 ⟨g, y, rfl⟩).symm]
  exact isSigmaCompact_iUnion _ fun g =>
    isSigmaCompact_range (inducedClass L.char g).continuous

variable [Fintype G] [Fintype (⊤ : Subgroup G)] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop}

/-- **The defect of a cap in a closed space**, embedded with its orientation. -/
theorem weightDefect_range_cap (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {e : C(L.Cap, X)} (he : IsOpenEmbedding e) (hee : ∀ (g : G) x, e (g • x) = g • e x)
    (heo : MapsOrientation e L.capOrientation O) {χ : G →* Circle} (hχ : Injective χ) {i : ℕ}
    (hi : i < Fintype.card G) (hm : eigenMultiplicity χ i = 2) {c t : ℤ}
    (hc : (L.order : ℤ) ∣ L.weight * c - 1)
    (ht : (χ (L.char (Multiplicative.ofAdd 1)) : ℂ) ^ i =
      ZMod.stdAddChar (t : ZMod L.order))
    {w : MonoidAlgebra ℚ G} (hw : w.mapDomain (·⁻¹) = w)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (range e) 2) = 4 * (pairSum L.order c t - pairSum L.order c 0) := by
  let incl : C(L.squareCorners.Punctured, L.Square) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the piece has the orientation of the square
  have hpull : pullbackOrientation (e.comp (inducedClass L.char 1)) O =
      pullbackOrientation incl fun (z : singularChain L.Square 4) p =>
        IsLocalCycleAt (-SquareSurface.realOrientation) z p := by
    rw [← pullbackOrientation_inducedOrientation (φ := L.char) L.isOrientation_punctured
      L.mapsOrientation_smul_punctured 1]
    refine ((L.isOrientation_capOrientation.pullback
      (isLocalHomeomorph_inducedClass 1)).eq_of_forall_imp (hO.pullback
        (he.isLocalHomeomorph.comp (isLocalHomeomorph_inducedClass 1))) fun z x hz => ?_).symm
    obtain ⟨V, hV, hxV, hinj, z', hz', hzz', hO'⟩ := hz
    refine ⟨V, hV, hxV, fun a ha b hb hab => hinj ha hb (he.injective hab), z', hz', hzz', ?_⟩
    rw [singularChainPush_comp]
    exact heo _ _ hO'
  -- the power of the character
  set ψ : AddChar (ZMod L.order) ℂ :=
    { toFun := fun x => (χ (L.char (Multiplicative.ofAdd x)) : ℂ)
      map_zero_eq_one' := by rw [ofAdd_zero, map_one, map_one, Circle.coe_one]
      map_add_eq_mul' := fun x y => by rw [ofAdd_add, map_mul, map_mul, Circle.coe_mul] }
  obtain ⟨u, hu⟩ : ∃ u : ℤ,
      (χ (L.char (Multiplicative.ofAdd 1)) : ℂ) = ZMod.stdAddChar (u : ZMod L.order) := by
    obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp L.order (NeZero.ne _)).eq_pow_of_pow_eq_one
      (ξ := ψ 1) (by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one])
    refine ⟨k, (show ψ 1 = _ from hk.symm.trans ?_)⟩
    rw [ZMod.stdAddChar_apply, Int.cast_natCast, ← Complex.exp_nat_mul, ZMod.toCircle_natCast]
    congr 1
    ring
  rw [weightDefect_cap (b := L.weight) hO hg hc L.isUnit_weight he hee
      L.isOrientation_square
      (SquareSurface.selfPairing_neg_realOrientation L.isOrientation_square)
      (hpull ▸ mapsOrientation_pullbackOrientation_self L.isOrientation_square
        Subtype.val_injective) hχ hu hi hm hw hneg hpos]
  congr 2
  refine pairSum_congr (by simp) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
  rw [hu, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] at ht
  push_cast
  exact sub_eq_zero.2 (ZMod.injective_stdAddChar ht)

end Leg

/-- The legs which are capped. -/
private abbrev CapIndex {G : Type} [CommGroup G] (L : Fin 3 → Leg G) : Type :=
  {l : Fin 3 // (L l).order ≠ 1}

private instance {G : Type} [CommGroup G] {L : Fin 3 → Leg G} (k : CapIndex L) :
    Fact (1 < (L k.1).order) :=
  ⟨Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨NeZero.ne _, k.2⟩⟩

/-- The places of the fillings and of the caps. -/
private abbrev Place {G : Type} [CommGroup G] (L : Fin 3 → Leg G) (R : ℕ) : Type :=
  Fin R ⊕ Σ k : CapIndex L, Fin (R / (L k.1).order ^ 2)

/-- The bases of their ends. -/
private abbrev PlaceBase {G : Type} [CommGroup G] (L : Fin 3 → Leg G) (E : Type) (R : ℕ) :
    Place L R → Type
  | .inl _ => E
  | .inr k => Manifold.Sheets (ZMod (L k.1.1).order × ZMod (L k.1.1).order)
      (InducedQuotient (L k.1.1).char (RotSphere (L k.1.1).rot))

/-- Their spaces. -/
private abbrev PlaceSpace {G : Type} [CommGroup G] (L : Fin 3 → Leg G) (Z : Type) (R : ℕ) :
    Place L R → Type
  | .inl _ => Z
  | .inr k => (L k.1.1).Cap

/-- **The bound of an ended manifold with a filling.**  See the module docstring. -/
theorem EndedManifold.abs_add_capTerms_le {G : Type} [CommGroup G] [Fintype G]
    {L : Fin 3 → Leg G} {E A Z N B : Type}
    [TopologicalSpace E] [T2Space E] [CompactSpace E] [Nonempty E]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [IsManifold (𝓡 3) ∞ E] [MulAction G E]
    [ContinuousConstSMul G E]
    [TopologicalSpace A] [T2Space A] [SigmaCompactSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [IsManifold (𝓡 4) ∞ A] [MulAction G A]
    [ContinuousConstSMul G A]
    [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [MulAction G N]
    [TopologicalSpace B] [PathConnectedSpace B]
    (D : EndedManifold L E A) {π : C(E, B)} (hπ : IsQuotientCoveringMap π G)
    (F : CoverFilling G E Z N) {χ : G →* Circle} (hχ : Injective χ) {i : ℕ}
    (hi : i < Fintype.card G) (hm : eigenMultiplicity χ i = 2) {σ : ℤ}
    (hA : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X] (O : singularChain X 4 → X → Prop) (hO : IsOrientation O),
      (∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O) →
      ∀ j : C(A, X), IsOpenEmbedding j → (∀ (g : G) (x : A), j (g • x) = g • j x) →
      MapsOrientation j (fun z x => IsLocalCycleAt D.orientation z x) O →
      ∀ w : ℚ[G], IsUnit w → w.mapDomain (·⁻¹) = w →
      (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
        fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
      (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
        0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
      weightDefect (Oriented.selfPairing hO (k := 2) rfl) (cohomologyRep G X 2) w
        (classesIn (range j) 2) = 4 * σ)
    {n : ℕ}
    (hF : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
      [ContinuousConstSMul G X] (O : singularChain X 4 → X → Prop) (hO : IsOrientation O),
      (∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O) →
      ∀ j : C(Z, X), IsOpenEmbedding j → (∀ (g : G) (x : Z), j (g • x) = g • j x) →
        (Oriented.selfPairing hO (k := 2) rfl).signatureOn
            (classesIn (range j) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) = 0 ∧
        ∀ w : ℚ[G], IsUnit w → w.mapDomain (·⁻¹) = w →
          (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
            fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
          (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
            0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
          (((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
              (classesIn (range j) 2) -
            (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range j) 2)).natAbs ≤
              4 * (1 + n))
    {c t : Fin 3 → ℤ} (hc : ∀ l, ((L l).order : ℤ) ∣ (L l).weight * c l - 1)
    (ht : ∀ l, (χ ((L l).char (Multiplicative.ofAdd 1)) : ℂ) ^ i =
      ZMod.stdAddChar (t l : ZMod (L l).order)) :
    |(σ : ℚ) + ∑ l, capTerm (L l).order (c l) (t l)| ≤ 1 + n := by
  classical
  -- the numbers
  set R := (∏ l, (L l).order) ^ 2 with hRdef
  have hR : 0 < R := pow_pos (Finset.prod_pos fun l _ => NeZero.pos _) 2
  have : NeZero R := ⟨hR.ne'⟩
  have hcard : ∀ k : CapIndex L, R / (L k.1).order ^ 2 * (L k.1).order ^ 2 = R := fun k =>
    Nat.div_mul_cancel (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ k.1)) 2)
  let η : ∀ k : CapIndex L,
      Fin (R / (L k.1).order ^ 2) × (ZMod (L k.1).order × ZMod (L k.1).order) ≃ Fin R := fun k =>
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, ← sq, hcard])
  -- the copies of the manifold
  let A' := Manifold.Sheets (Fin R) A
  let oA' : Manifold.Orientation (𝓡 4) A' := Manifold.Sheets.orientation fun _ => D.orientation
  let OA : singularChain A 4 → A → Prop := fun z x => IsLocalCycleAt D.orientation z x
  let OA' : singularChain A' 4 → A' → Prop := fun z x => IsLocalCycleAt oA' z x
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have hOA : IsOrientation OA := Manifold.isOrientation_isLocalCycleAt _ hfin (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hOA' : IsOrientation OA' := Manifold.isOrientation_isLocalCycleAt _ hfin (by norm_num)
    fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  let mkC : Fin R → C(A, A') := fun s =>
    ⟨Manifold.Sheets.mk s, (Manifold.Sheets.isOpenEmbedding_mk s).continuous⟩
  have hmk : ∀ s, MapsOrientation (mkC s) OA OA' := fun s z x hz =>
    hz.push hfin _ (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((Manifold.Sheets.contMDiff_mk (n := ∞) s).mdifferentiableAt (by simp))
      (Manifold.Sheets.preserves_mk (fun _ => D.orientation) s x)
      fun _ h => (Manifold.Sheets.isOpenEmbedding_mk s).injective h
  have hsmA : ∀ g : G, MapsOrientation ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) OA OA :=
    fun g z x hz => hz.push hfin _ (BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x))
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 4))
      ((D.contMDiff_smul g).mdifferentiableAt (by simp)) (D.preserves_smul g x)
      fun _ h => (Homeomorph.smul g).injective h
  have hsmA' : ∀ g : G, MapsOrientation ((Homeomorph.smul g : A' ≃ₜ A') : C(A', A')) OA' OA' :=
    fun g => mapsOrientation_of_cover (f := mkC) (P := fun _ => OA)
      (fun x => ⟨Manifold.Sheets.index x, Manifold.Sheets.proj x, rfl⟩) (fun _ => hOA) hOA' hOA'
      hmk (Homeomorph.smul g).injective fun s z x hz => by
        rw [show ((Homeomorph.smul g : A' ≃ₜ A') : C(A', A')).comp (mkC s) =
            (mkC s).comp ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) from rfl, singularChainPush_comp]
        exact hmk s _ _ (hsmA g z x hz)
  -- the ends of the copies
  let endC : Fin R → C(E × ℝ, A') := fun s =>
    (mkC s).comp ⟨D.endMap, D.isOpenEmbedding_endMap.continuous⟩
  have hend : ∀ s, IsOpenEmbedding (endC s) := fun s =>
    (Manifold.Sheets.isOpenEmbedding_mk s).comp D.isOpenEmbedding_endMap
  choose F' hF'c hF'i hF'e hF'n hF'o using fun s => F.exists_matched hπ hOA' hsmA' (hend s)
    fun g l u => congrArg (Manifold.Sheets.mk s) (D.endMap_smul g l u)
  -- the tips in the copies
  let tip : ∀ k : Σ k : CapIndex L, Fin (R / (L k.1).order ^ 2),
      ∀ _ : ZMod (L k.1.1).order × ZMod (L k.1.1).order,
        InducedQuotient (L k.1.1).char (RotSphere (L k.1.1).rot) × ℝ → A' :=
    fun k q p => Manifold.Sheets.mk (η k.1 (k.2, q))
      (D.leg k.1.1 ((L k.1.1).tipCylinder one_pos p))
  have htip : ∀ k q, IsOpenEmbedding (tip k q) := fun k q =>
    (Manifold.Sheets.isOpenEmbedding_mk _).comp
      ((D.isOpenEmbedding_leg _).comp ((L k.1.1).isOpenEmbedding_tipCylinder one_pos))
  have htipd : ∀ k q q', q ≠ q' → Disjoint (range (tip k q)) (range (tip k q')) := by
    intro k q q' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hne (congrArg Prod.snd ((η k.1).injective (congrArg Manifold.Sheets.index e))).symm
  -- the caps are manifolds
  have hsq : ∀ k : CapIndex L, ∀ h : Multiplicative (ZMod (L k.1).order),
      ContMDiff (𝓡 4) (𝓡 4) ∞ (h • · : (L k.1).squareCorners.Punctured →
        (L k.1).squareCorners.Punctured) := fun k =>
    (L k.1).squareCorners.contMDiff_smul_punctured
      fun h => SquareSurface.contMDiff_smul_euclidean h
  have hcapM : ∀ k : CapIndex L, IsManifold (𝓡 4) ∞ (L k.1).Cap := fun k =>
    isManifold_inducedQuotient (hsq k)
  let topL : ∀ j, TopologicalSpace (PlaceBase L E R j) := by
    rintro (_ | _) <;> exact inferInstance
  let actL : ∀ j, MulAction G (PlaceBase L E R j) := by
    rintro (_ | _) <;> exact inferInstance
  let topP : ∀ j, TopologicalSpace (PlaceSpace L Z R j) := by
    rintro (_ | _) <;> exact inferInstance
  let actP : ∀ j, MulAction G (PlaceSpace L Z R j) := by
    rintro (_ | _) <;> exact inferInstance
  let topN : ∀ j, TopologicalSpace (PlaceSpace L N R j) := by
    rintro (_ | _) <;> exact inferInstance
  let actN : ∀ j, MulAction G (PlaceSpace L N R j) := by
    rintro (_ | _) <;> exact inferInstance
  let chN : ∀ j, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (PlaceSpace L N R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, ContinuousConstSMul G (PlaceSpace L Z R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, CompactSpace (PlaceBase L E R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, Nonempty (PlaceBase L E R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, T2Space (PlaceSpace L Z R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, T2Space (PlaceSpace L N R j) := by
    rintro (_ | _) <;> exact inferInstance
  have : ∀ j, SigmaCompactSpace (PlaceSpace L N R j) := by
    rintro (_ | ⟨k, _⟩)
    exacts [‹SigmaCompactSpace N›, (L k.1).sigmaCompactSpace_cap]
  have : ∀ j, IsManifold (𝓡 4) ∞ (PlaceSpace L N R j) := by
    rintro (_ | ⟨k, _⟩)
    exacts [‹IsManifold (𝓡 4) ∞ N›, hcapM k]
  let OP : ∀ j, singularChain (PlaceSpace L Z R j) 4 → PlaceSpace L Z R j → Prop
    | .inl s => (F' s).orientation
    | .inr k => (L k.1.1).capOrientation
  have : Nonempty (Place L R) := ⟨.inl ⟨0, hR⟩⟩
  let M : EndMatching G A' (PlaceBase L E R) (PlaceSpace L Z R) (PlaceSpace L N R) OA' OP :=
    { free_first := fun g x h => D.free g _ (congrArg Manifold.Sheets.proj h)
      contMDiff_first := fun g => Manifold.Sheets.contMDiff_map id (D.contMDiff_smul g)
      isOrientation_first := hOA'
      mapsOrientation_first := hsmA'
      free_piece := by
        rintro (s | k) g x h
        · exact F.free g x h
        · exact eq_one_of_smul_inducedQuotient h
      isOrientation_piece := by
        rintro (s | k)
        · exact (F' s).isOrientation
        · exact (L k.1.1).isOrientation_capOrientation
      mapsOrientation_piece := by
        rintro (s | k) g
        · exact (F' s).mapsOrientation_smul g _ fun _ => rfl
        · exact (L k.1.1).mapsOrientation_smul_capOrientation g
      contMDiff_smooth := by
        rintro (s | k) g
        · exact F.contMDiff_smul g
        · exact contMDiff_smul_inducedQuotient (hsq k.1) g
      incl := fun
        | .inl _ => F.incl
        | .inr _ => id
      isOpenEmbedding_incl := by
        rintro (s | k)
        · exact F.isOpenEmbedding_incl
        · exact IsOpenEmbedding.id
      incl_smul := by
        rintro (s | k) g y
        · exact F.incl_smul g y
        · rfl
      singularNhd := fun
        | .inl _ => F.singularNhd
        | .inr _ => ∅
      isOpen_singularNhd := by
        rintro (s | k)
        · exact F.isOpen_singularNhd
        · exact isOpen_empty
      eq_one_of_mem := by
        rintro (s | k) g z hz hz'
        · exact F.eq_one_of_mem g z hz hz'
        · exact hz.elim
      exists_smul_mem := by
        rintro (s | k) z hz
        · exact F.exists_smul_mem z hz
        · exact absurd ⟨z, rfl⟩ hz
      first := fun
        | .inl s => endC s
        | .inr k => familyEnd (tip k)
      isOpenEmbedding_first := by
        rintro (s | k)
        · exact hend s
        · exact isOpenEmbedding_familyEnd (htip k) (htipd k)
      disjoint_first := by
        rintro (s | ⟨k, c⟩) (s' | ⟨k', c'⟩) hne <;> refine disjoint_left.2 ?_
        · rintro _ ⟨p, rfl⟩ ⟨p', e⟩
          exact hne (congrArg Sum.inl (congrArg Manifold.Sheets.index e).symm)
        · rintro _ ⟨p, rfl⟩ ⟨⟨⟨q, l⟩, u⟩, e⟩
          obtain ⟨g, v, hl⟩ := exists_inducedClass_eq l
          refine D.endMap_ne_leg p k'.1 g ((L k'.1).tipPoint one_pos (v, u)) ?_
            (((congrArg Manifold.Sheets.proj e).symm).trans ?_)
          · rw [Leg.coe_tipPoint]
            exact (norm_mem_Ioo _).2
          · rw [← Leg.tipCylinder_class, hl]
            rfl
        · rintro _ ⟨⟨⟨q, l⟩, u⟩, rfl⟩ ⟨p, e⟩
          obtain ⟨g, v, hl⟩ := exists_inducedClass_eq l
          refine D.endMap_ne_leg p k.1 g ((L k.1).tipPoint one_pos (v, u)) ?_
            ((congrArg Manifold.Sheets.proj e).trans ?_)
          · rw [Leg.coe_tipPoint]
            exact (norm_mem_Ioo _).2
          · rw [← Leg.tipCylinder_class, hl]
            rfl
        · rintro _ ⟨⟨⟨q, l⟩, u⟩, rfl⟩ ⟨⟨⟨q', l'⟩, u'⟩, e⟩
          by_cases hk : k' = k
          · subst hk
            exact hne (congrArg (fun c => Sum.inr (Sigma.mk k' c))
              (Prod.ext_iff.1 ((η k').injective (congrArg Manifold.Sheets.index e))).1).symm
          · exact disjoint_left.1 (D.disjoint_leg k'.1 k.1 fun h => hk (Subtype.ext h))
              ⟨_, rfl⟩ ⟨_, (congrArg Manifold.Sheets.proj e).symm⟩
      isClosed_tail := by
        rintro (s | k) u
        · show IsClosed ((Manifold.Sheets.mk s ∘ D.endMap) '' _)
          rw [image_comp]
          exact IsClosedEmbedding.sigmaMk.isClosedMap _ (D.isClosed_tail u)
        · refine (image_familyEnd (tip k) (Ici u)).symm ▸
            (isClosed_iUnion_of_finite fun q => ?_ :
              IsClosed (⋃ q, tip k q '' (univ ×ˢ Ici u)))
          show IsClosed ((Manifold.Sheets.mk _ ∘
            fun p => D.leg k.1.1 ((L k.1.1).tipCylinder one_pos p)) '' _)
          rw [image_comp]
          exact IsClosedEmbedding.sigmaMk.isClosedMap _
            (D.isClosed_tail_tip k.1.1 k.1.2 one_pos le_rfl u)
      isCompact_rest := fun u => by
        have hδ := radiusAt_mem_Ioo (r := (1 : ℝ)) one_pos (-u)
        have hK := D.isCompact_rest u (radiusAt 1 (-u)) hδ.1 hδ.2.le
        convert isCompact_iUnion fun s : Fin R => hK.image (mkC s).continuous using 1
        ext x
        obtain ⟨s, y, rfl⟩ : ∃ s y, Manifold.Sheets.mk s y = x := ⟨_, _, rfl⟩
        constructor
        · intro hx
          refine mem_iUnion.2 ⟨s, y, fun hy => hx ?_, rfl⟩
          rcases hy with ⟨p, hp, rfl⟩ | hy
          · exact mem_iUnion.2 ⟨.inl s, p, hp, rfl⟩
          · simp only [mem_iUnion] at hy
            obtain ⟨l, hl, g, v, hv, rfl⟩ := hy
            have hv' : inducedClass (L l).char g v ∈
                (L l).tipCylinder one_pos '' (univ ×ˢ Ioi u) := by
              rw [(L l).image_tipCylinder_Ioi one_pos hl]
              exact mem_iUnion.2 ⟨g, v, hv, rfl⟩
            obtain ⟨⟨p, u'⟩, ⟨-, hu'⟩, e⟩ := hv'
            let cq := (η ⟨l, hl⟩).symm s
            refine mem_iUnion.2 ⟨.inr ⟨⟨l, hl⟩, cq.1⟩, (⟨cq.2, p⟩, u'), ⟨trivial, hu'⟩, ?_⟩
            show Manifold.Sheets.mk (η ⟨l, hl⟩ (cq.1, cq.2)) (D.leg l _) = _
            rw [e, Prod.mk.eta, Equiv.apply_symm_apply]
        · intro hx hx'
          obtain ⟨s', y', hy', e⟩ := mem_iUnion.1 hx
          obtain rfl : y' = y := congrArg Manifold.Sheets.proj e
          obtain ⟨s'' | k, p, hp, e'⟩ := mem_iUnion.1 hx'
          · exact hy' (Or.inl ⟨p, hp, congrArg Manifold.Sheets.proj e'⟩)
          · refine hy' (Or.inr ?_)
            obtain ⟨⟨q, l⟩, u'⟩ := p
            have hv' : (L k.1.1).tipCylinder one_pos (l, u') ∈
                (L k.1.1).tipCylinder one_pos '' (univ ×ˢ Ioi u) :=
              ⟨(l, u'), ⟨trivial, hp.2⟩, rfl⟩
            rw [(L k.1.1).image_tipCylinder_Ioi one_pos k.1.2] at hv'
            obtain ⟨g, v, hv, e''⟩ := mem_iUnion.1 hv'
            simp only [mem_iUnion]
            exact ⟨k.1.1, k.1.2, g, v, hv,
              (congrArg (D.leg k.1.1) e'').trans (congrArg Manifold.Sheets.proj e')⟩
      first_smul := by
        rintro (s | k) g l u
        · exact congrArg (Manifold.Sheets.mk s) (D.endMap_smul g l u)
        · exact congrArg (Manifold.Sheets.mk _)
            ((congrArg (D.leg _) ((L k.1.1).tipCylinder_smul one_pos g _ u)).trans
              (D.leg_smul _ g _))
      last := fun
        | .inl _ => F.cylinder
        | .inr k => (L k.1.1).squareCorners.cornerEnd (L k.1.1).char
      isCylinderEnd_last := by
        rintro (s | k)
        · exact F.isCylinderEnd
        · exact (L k.1.1).squareCorners.isCylinderEnd_cornerEnd (L k.1.1).char
      last_smul := by
        rintro (s | k) g l u
        · exact F.cylinder_smul g l u
        · exact (L k.1.1).squareCorners.cornerEnd_smul (L k.1.1).char g _ _ u
      lastSmooth := fun
        | .inl _ => F.endMap
        | .inr k => (L k.1.1).squareCorners.cornerEnd (L k.1.1).char
      incl_lastSmooth := by
        rintro (s | k) p
        · exact F.incl_endMap p
        · rfl
      exists_transition := by
        rintro (s | k) p
        · obtain ⟨Ψ, hp, hΨ⟩ := D.isLocalDiffeomorph_endMap p
          let flip : Diffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (E × ℝ) (E × ℝ) ∞ :=
            (Diffeomorph.refl (𝓡 3) E ∞).prodCongr
              (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
          refine ⟨fun y => F.endMap (flip (Ψ.symm (Manifold.Sheets.proj y))), ?_, ?_⟩
          · refine IsLocalDiffeomorphAt.comp (g := F.endMap ∘ flip ∘ Ψ.symm) (𝓡 4) _
              (Manifold.Sheets.isLocalDiffeomorph_proj _) ?_
            show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ _ (D.endMap p)
            rw [hΨ hp]
            refine IsLocalDiffeomorphAt.comp (g := F.endMap ∘ flip) (𝓡 4) _
              ⟨Ψ.symm, Ψ.map_source hp, fun _ _ => rfl⟩ ?_
            exact IsLocalDiffeomorphAt.comp (g := F.endMap) (𝓡 4) _
              (flip.isLocalDiffeomorph _) (F.isLocalDiffeomorph_endMap _)
          · filter_upwards [Ψ.open_source.mem_nhds hp] with q hq
            show F.endMap (flip (Ψ.symm (D.endMap q))) = F.endMap (flipLine q)
            rw [hΨ hq]
            exact congrArg (F.endMap ∘ flip) (Ψ.left_inv hq)
        · obtain ⟨⟨q, l⟩, u⟩ := p
          obtain ⟨φ, hφ, hev⟩ := (L k.1.1).exists_capTransition one_pos q
            (D.isOpenEmbedding_leg _) (D.isLocalDiffeomorph_leg _) (l, u)
          refine ⟨φ ∘ Manifold.Sheets.proj, ?_, ?_⟩
          · show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ _
              (Manifold.Sheets.mk (η k.1 (k.2, q)) _ : A')
            exact IsLocalDiffeomorphAt.comp (g := φ) (𝓡 4) _
              (Manifold.Sheets.isLocalDiffeomorph_proj (n := ∞) _) hφ
          have hcont : ContinuousAt
              (fun p : Manifold.Sheets _ _ × ℝ => (Manifold.Sheets.proj p.1, p.2))
              (Manifold.Sheets.mk q l, u) :=
            ((Manifold.Sheets.continuous_proj.comp continuous_fst).prodMk
              continuous_snd).continuousAt
          have hidx : ∀ᶠ p : Manifold.Sheets (ZMod (L k.1.1).order × ZMod (L k.1.1).order)
              (InducedQuotient (L k.1.1).char (RotSphere (L k.1.1).rot)) × ℝ in
              𝓝 (Manifold.Sheets.mk q l, u), Manifold.Sheets.index p.1 = q :=
            ((Manifold.Sheets.isOpen_index q).preimage continuous_fst).mem_nhds rfl
          filter_upwards [hcont.eventually hev, hidx] with p hp hpq
          show φ (D.leg k.1.1 ((L k.1.1).tipCylinder one_pos (Manifold.Sheets.proj p.1, p.2))) =
            (L k.1.1).squareCorners.cornerEnd (L k.1.1).char (flipLine p)
          rw [hp]
          subst hpq
          rfl
      preserves := by
        rintro (s | k)
        · have h := hF'o s
          simp only [hF'c s] at h
          exact h
        · let L' := L k.1.1
          let a : C(InducedQuotient L'.char (RotSphere L'.rot) × ℝ, A) :=
            ⟨fun p => D.leg k.1.1 (L'.tipCylinder one_pos p),
              (D.isOpenEmbedding_leg _).continuous.comp
                (L'.isOpenEmbedding_tipCylinder one_pos).continuous⟩
          let f : ∀ q : ZMod L'.order × ZMod L'.order,
              C(InducedQuotient L'.char (RotSphere L'.rot) × ℝ,
                Manifold.Sheets (ZMod L'.order × ZMod L'.order)
                  (InducedQuotient L'.char (RotSphere L'.rot)) × ℝ) := fun q =>
            ⟨Prod.map (Manifold.Sheets.mk q) id,
              (Manifold.Sheets.isOpenEmbedding_mk q).continuous.prodMap continuous_id⟩
          have hfe : ∀ q, IsOpenEmbedding (f q) := fun q =>
            (Manifold.Sheets.isOpenEmbedding_mk q).prodMap IsOpenEmbedding.id
          have ha : IsOpenEmbedding a :=
            (D.isOpenEmbedding_leg _).comp (L'.isOpenEmbedding_tipCylinder one_pos)
          refine mapsOrientation_of_cover (f := f) (P := fun _ => pullbackOrientation a OA)
            (fun p => ⟨Manifold.Sheets.index p.1, (Manifold.Sheets.proj p.1, p.2), rfl⟩)
            (fun _ => hOA.pullback ha.isLocalHomeomorph)
            (hOA'.pullback (isOpenEmbedding_familyEnd (htip k) (htipd k)).isLocalHomeomorph)
            L'.isOrientation_capOrientation (fun q => ?_)
            ((L'.squareCorners.injective_cornerEnd L'.char).comp
              (LeftInverse.injective (g := flipLine) flipLine_flipLine)) fun q => ?_
          · refine mapsOrientation_pullbackOrientation_of_forall (hfe q).injective
              (hfe q).isOpenMap (fun x x' e => congrArg Manifold.Sheets.proj e) fun z p hz => ?_
            rw [← singularChainPush_comp]
            have h := hmk (η k.1 (k.2, q)) _ _ hz
            rw [← singularChainPush_comp] at h
            exact h
          · exact L'.mapsOrientation_cap one_pos q (D.isOpenEmbedding_leg _)
              (D.preserves_leg _) (D.isLocalDiffeomorph_leg _) (fun _ => rfl) fun _ => rfl }
  obtain ⟨X, _, _, _, _, _, O, hO, jA, jP, hgO, ⟨hjA, hjAs, hjAo⟩, hjP, heq⟩ :=
    M.exists_closedModel hχ
  -- the copies
  let jW : Fin R → C(A, X) := fun s => jA.comp (mkC s)
  have hjW : ∀ s, IsOpenEmbedding (jW s) := fun s =>
    hjA.comp (Manifold.Sheets.isOpenEmbedding_mk s)
  have hjWs : ∀ s (g : G) x, jW s (g • x) = g • jW s x := fun s g x => hjAs g (mkC s x)
  have hinv : ∀ {Y : Type} [MulAction G Y] (f : Y → X),
      (∀ (g : G) x, f (g • x) = g • f x) → ∀ g : G, g • range f = range f := fun f hf g =>
    smul_range_of_forall g fun g x => ⟨g • x, hf g x⟩
  have hrange : range jA = ⋃ s, range (jW s) := by
    ext x
    simp only [mem_iUnion, mem_range]
    exact ⟨fun ⟨y, hy⟩ => ⟨Manifold.Sheets.index y, Manifold.Sheets.proj y, hy⟩,
      fun ⟨s, y, hy⟩ => ⟨Manifold.Sheets.mk s y, hy⟩⟩
  have hdW : Pairwise (onFun Disjoint fun s => range (jW s)) := fun s s' hne =>
    disjoint_left.2 fun x ⟨y, hy⟩ ⟨y', hy'⟩ =>
      hne (congrArg Manifold.Sheets.index (hjA.injective (hy.trans hy'.symm)))
  have hsplit : ∀ w : MonoidAlgebra ℚ G, w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
          (classesIn (range jA) 2) =
        ∑ s, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
          (classesIn (range (jW s)) 2) := fun w hw => by
    rw [hrange]
    exact signatureOn_weighted_classesIn_iUnion hO hgO (by norm_num) rfl even_two
      (fun s => (hjW s).isOpen_range) hdW (fun s => hinv _ (hjWs s)) hw
  have hall : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      (Fintype.card G : ℤ) *
          (∑ p, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
              w).signatureOn (classesIn (range (jW p)) 2) +
            (∑ l : CapIndex L, ∑ p : Fin (R / (L l.1).order ^ 2),
                ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
                  w).signatureOn (classesIn (range (jP (.inr ⟨l, p⟩))) 2) +
              ∑ p : Fin R, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2)
                w).signatureOn (classesIn (range (jP (.inl p))) 2))) =
        (circulantForm w).signatureOn ⊤ *
          (∑ p, (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range (jW p)) 2) +
            (∑ l : CapIndex L, ∑ p : Fin (R / (L l.1).order ^ 2),
                (Oriented.selfPairing hO (k := 2) rfl).signatureOn
                  (classesIn (range (jP (.inr ⟨l, p⟩))) 2) +
              ∑ p : Fin R, (Oriented.selfPairing hO (k := 2) rfl).signatureOn
                (classesIn (range (jP (.inl p))) 2))) := fun w hu hw => by
    have h := heq w hu hw
    have h1 := hsplit 1 (by simp [MonoidAlgebra.one_def])
    simp only [weighted_one] at h1
    rw [hsplit w hw, h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_sigma] at h
    linear_combination h
  have hb := CassonGordon.abs_add_capTerms_le (ι := CapIndex L) hO hgO hχ hi hm
    (fun p => hinv _ (hjWs p)) (fun l p => hinv _ (hjP (.inr ⟨l, p⟩)).2.1)
    (fun p => hinv _ (hjP (.inl p)).2.1) hall hR (Fintype.card_fin R) (Fintype.card_fin R)
    (N := fun l => (L l.1).order) (fun l => Or.inr (by rw [Fintype.card_fin, hcard]))
    (fun p => hA X O hO hgO (jW p) (hjW p) (hjWs p)
      fun z x hz => by
        rw [singularChainPush_comp]
        exact hjAo _ _ (hmk p z x hz))
    (c := fun l => c l.1) (t := fun l => t l.1)
    (fun l p w _ hw hneg hpos => (L l.1).weightDefect_range_cap hO hgO
      (hjP (.inr ⟨l, p⟩)).1 (hjP (.inr ⟨l, p⟩)).2.1 (hjP (.inr ⟨l, p⟩)).2.2 hχ hi hm
      (hc l.1) (ht l.1) hw hneg hpos)
    (fun p => (hF X O hO hgO (jP (.inl p)) (hjP (.inl p)).1 (hjP (.inl p)).2.1).1)
    (fun p => (hF X O hO hgO (jP (.inl p)) (hjP (.inl p)).1 (hjP (.inl p)).2.1).2)
  have hsum : ∑ l : CapIndex L, capTerm (L l.1).order (c l.1) (t l.1) =
      ∑ l, capTerm (L l).order (c l) (t l) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun l => (L l).order ≠ 1) (by simp)
      fun l => capTerm (L l).order (c l) (t l)]
    refine Finset.sum_filter_of_ne fun l _ h h1 => h ?_
    simp [capTerm, h1, pairSum, Knot.LensDefect.sawtooth]
  rwa [hsum] at hb

end CassonGordon

end
