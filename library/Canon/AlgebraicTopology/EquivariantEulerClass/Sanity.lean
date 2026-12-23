/-
Tests for the equivariant Euler class.
-/
import Canon.AlgebraicTopology.EquivariantEulerClass
import Canon.Lemmas.BorelConstruction.BundleAtlas
import Canon.Lemmas.Khovanov.Equivariant.Chern
import Canon.Lemmas.Khovanov.Equivariant.PointClass
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine
import Canon.Lemmas.Khovanov.Equivariant.PuncturedPlane
import Canon.Lemmas.RelativeCohomology.DegreeZero
import Canon.Lemmas.RelativeCohomology.StiefelWhitney
import Canon.Topology.VectorBundle.TautologicalQuotient

/-!
# Tests for `Topology.GVectorBundle.IsEulerClass`

* The bundle of rank `0` has the unit class as its Euler class, and over a nonempty space no
  other multiple of it, so the sign of the orientation class matters.
* The line bundle of every character has exactly one Euler class, that of its Thom class.
* A line bundle has no Euler class in degree `4`.
* A bundle with an invariant section without zeros, so the trivial line, has Euler class zero.
* On the punctured plane the Euler class of the determinant is not zero and its negative is no
  Euler class; that of the quotient line of `ℂ²` is the class of a point on every fibre `ℂP^1`.
* On a fibre `ℂ²` the Thom class is the product of the classes of the two lines; over `ℂP^1` the
  Euler class of `ℂ²` is the product of those of its two lines, and only its multiple one is an
  Euler class.
* An example: the determinant line of `U(2)` over `U(2)` acting on itself.
-/

namespace Topology.GVectorBundle

open Bundle MulAction AlgebraicTopology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The value of a class at a point of a fibre is that of its restriction to the
fibre. -/
theorem map_const_fibreFrame (E : GVectorBundle.{0, 0, 0} G X) {n m : ℕ}
    (p : MilnorJoin.Point G) (x : X) (φ : (Fin n → ℂ) ≃ₗ[ℂ] E.Fiber x)
    (c : relativeCohomology ℤ (borelSpace G (TotalSpace ℂ E.Fiber)) ℤ E.borelNonzero m) :
    relativeCohomology.map ℤ ℤ m (ContinuousMap.const Unit (E.fibreFrame p x φ 0))
        (Set.mapsTo_empty _ _) c =
      relativeCohomology.map ℤ ℤ m (ContinuousMap.const Unit (0 : Fin n → ℂ))
        (Set.mapsTo_empty _ _ : Set.MapsTo _ (∅ : Set Unit) ({0}ᶜ : Set (Fin n → ℂ)))
        (relativeCohomology.map ℤ ℤ m (E.fibreFrame p x φ) (E.mapsTo_fibreFrame p x φ) c) := by
  have h : Set.MapsTo ((E.fibreFrame p x φ).comp (ContinuousMap.const Unit (0 : Fin n → ℂ)))
      (∅ : Set Unit) E.borelNonzero := Set.mapsTo_empty _ _
  rw [relativeCohomology.map_map ℤ ℤ m (E.fibreFrame p x φ)
    (ContinuousMap.const Unit (0 : Fin n → ℂ)) (E.mapsTo_fibreFrame p x φ) (Set.mapsTo_empty _ _)
    c h]
  exact LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ m _ h
    (ContinuousMap.ext fun _ => rfl)) c

/-- The bundle of rank `0` over `X`. -/
noncomputable def zeroBundle : GVectorBundle.{0, 0, 0} G X :=
  ofRepresentation X (1 : Representation ℂ G (Fin 0 → ℂ))
    (continuous_of_const fun _ _ => funext fun i => i.elim0)

/-- The bundle of rank `0` has nothing off the zero section. -/
theorem borelNonzero_zeroBundle : (zeroBundle (G := G) X).borelNonzero = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, h, _⟩ => h.2 (funext fun i => i.elim0)

/-- The unit class is the only Thom class of the bundle of rank `0`. -/
theorem isThomClass_zero_iff
    (u : relativeCohomology ℤ (borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) ℤ
      (zeroBundle (G := G) X).borelNonzero 0) :
    (zeroBundle (G := G) X).IsThomClass 0 u ↔
      u = relativeCohomology.unitClass ℤ (borelNonzero_zeroBundle X) := by
  have hmap : ∀ p x (φ : (Fin 0 → ℂ) ≃ₗ[ℂ] (zeroBundle (G := G) X).Fiber x),
      relativeCohomology.map ℤ ℤ 0 ((zeroBundle (G := G) X).fibreFrame p x φ)
        ((zeroBundle (G := G) X).mapsTo_fibreFrame p x φ)
        (relativeCohomology.unitClass ℤ (borelNonzero_zeroBundle X)) =
      relativeCohomology.complexGenerator 0 := fun p x φ =>
    relativeCohomology.map_unitClass ℤ _ _ complexCompl_zero_eq_empty (borelNonzero_zeroBundle X)
  constructor
  · intro h
    refine sub_eq_zero.1 (relativeCohomology.eq_zero_of_forall_map_const_eq_zero ℤ _ fun a => ?_)
    obtain ⟨p, ⟨x, v⟩, rfl⟩ := BorelChart.exists_mk a
    let φ : (Fin 0 → ℂ) ≃ₗ[ℂ] (zeroBundle (G := G) X).Fiber x := LinearEquiv.refl ℂ _
    have ha : BorelConstruction.mk p (⟨x, v⟩ : TotalSpace ℂ (zeroBundle (G := G) X).Fiber) =
        (zeroBundle (G := G) X).fibreFrame p x φ 0 :=
      congrArg (fun w => BorelConstruction.mk p
        (⟨x, w⟩ : TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) (funext fun i => i.elim0)
    rw [ha, map_const_fibreFrame X (zeroBundle (G := G) X) p x φ, map_sub, h p x φ, hmap p x φ,
      sub_self, map_zero]
  · intro h p x φ
    rw [h]
    exact hmap p x φ

/-- The multiples of the unit class that are the Euler class of the bundle of rank `0` over a
nonempty space: the unit class only. -/
theorem isEulerClass_zero_iff [Nonempty X] (k : ℤ) :
    (zeroBundle (G := G) X).IsEulerClass 0
        (k • relativeCohomology.forget ℤ (borelSpace G X) ℤ ∅ 0
          (relativeCohomology.unitClass ℤ rfl)) ↔ k = 1 := by
  have hpull : singularCohomologyB.map ℤ ℤ 0
      (BorelChart.mapSpace (zeroBundle (G := G) X).projMap (zeroBundle (G := G) X).projMap_smul)
      (relativeCohomology.forget ℤ (borelSpace G X) ℤ ∅ 0
        (relativeCohomology.unitClass ℤ rfl)) =
      relativeCohomology.forget ℤ
        (borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) ℤ ∅ 0
        (relativeCohomology.unitClass ℤ rfl) := rfl
  have hforget : relativeCohomology.forget ℤ
        (borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) ℤ
        (zeroBundle (G := G) X).borelNonzero 0
        (relativeCohomology.unitClass ℤ (borelNonzero_zeroBundle X)) =
      relativeCohomology.forget ℤ
        (borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) ℤ ∅ 0
        (relativeCohomology.unitClass ℤ rfl) := rfl
  constructor
  · rintro ⟨-, u, hu, -, hc⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    have : Nonempty (borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) :=
      ⟨BorelConstruction.mk (MilnorJoin.vertex 1) ⟨x, (0 : Fin 0 → ℂ)⟩⟩
    rw [(isThomClass_zero_iff X u).1 hu, map_zsmul, hpull, hforget, ← sub_eq_zero] at hc
    have h := (relativeCohomology.forget_smul_unitClass_eq_zero_iff
      (X := borelSpace G (TotalSpace ℂ (zeroBundle (G := G) X).Fiber)) ℤ (k - 1)).1
      (by rw [sub_zsmul, one_zsmul, map_add, map_zsmul, map_neg, ← sub_eq_add_neg]; exact hc)
    omega
  · rintro rfl
    refine ⟨fun _ => Module.finrank_fin_fun (n := 0) ℂ, _,
      (isThomClass_zero_iff X _).2 rfl, fun v => (isThomClass_zero_iff X v).1, ?_⟩
    rw [one_smul, hpull, hforget]

variable {χ : Representation ℂ G (Fin 1 → ℂ)}
  (hχ : Continuous fun p : G × (Fin 1 → ℂ) => χ p.1 p.2)

/-- The cover of the line bundle of a character by the trivialization of the product. -/
noncomputable def characterCover :
    BorelChart.LineCover (ofRepresentation X χ hχ) where
  triv _ := Trivialization.ofEquivProd (totalSpaceProd X (Fin 1 → ℂ)) fun _ => rfl
  cover := Set.iUnion_const _
  linear _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The line bundle of a character has exactly one Euler class. -/
theorem existsUnique_isEulerClass_character :
    ∃! c, (ofRepresentation X χ hχ).IsEulerClass 1 c :=
  ⟨_, ((characterCover X hχ).isEulerClass_iff _).2 rfl,
    fun c h => ((characterCover X hχ).isEulerClass_iff c).1 h⟩

/-- The Euler class of the line bundle of a character is the pull-back of the Thom class of its
atlas along the zero section. -/
theorem isEulerClass_character_euler :
    (ofRepresentation X χ hχ).IsEulerClass 1 ((characterCover X hχ).borelAtlas.euler ℤ) :=
  ((characterCover X hχ).isEulerClass_iff _).2 rfl

/-- Non-example: a line bundle over a nonempty space has no Euler class in degree `4`. -/
theorem not_isEulerClass_two_character [Nonempty X]
    (c : singularCohomologyB ℤ (borelSpace G X) ℤ 4) :
    ¬ (ofRepresentation X χ hχ).IsEulerClass 2 c := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := (h.1 x).symm.trans (Module.finrank_fin_fun (n := 1) ℂ)
  omega

end Topology.GVectorBundle

namespace Topology.GVectorBundle

/-- Example: the determinant line of `U(2)` over `U(2)` acting on itself by translations has an
Euler class. -/
theorem exists_isEulerClass_det :
    ∃ c, (ofRepresentation (Matrix.unitaryGroup (Fin 2) ℂ)
      (unitaryDetRep 2)
      (continuous_unitaryDetRep 2)).IsEulerClass 1 c :=
  ⟨_, ((characterCover _ _).isEulerClass_iff _).2 rfl⟩

end Topology.GVectorBundle

namespace Topology.GVectorBundle

open Bundle MulAction AlgebraicTopology

/-- A class relative to the whole space is zero as a class of the space. -/
theorem forget_univ_eq_zero {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (c : relativeCohomology ℤ Y ℤ Set.univ n) :
    relativeCohomology.forget ℤ Y ℤ Set.univ n c = 0 := by
  induction c using Submodule.Quotient.induction_on with
  | _ φ =>
    have h1 : singularCochainMap ℤ ℤ n ((ContinuousMap.id Y).restrict Set.univ) φ.1 = 0 := φ.2.1
    let r : C(Y, (Set.univ : Set Y)) :=
      ⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩
    have h2 : φ.1 = 0 := by
      have := congrArg (singularCochainMap ℤ ℤ n r) h1
      rw [map_zero, ← LinearMap.comp_apply, ← singularCochainMap_comp] at this
      rwa [show ((ContinuousMap.id Y).restrict Set.univ).comp r = ContinuousMap.id Y from rfl,
        singularCochainMap_id] at this
    rw [show φ = 0 from Subtype.ext h2]
    rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **A bundle with an invariant section without zeros has Euler class zero.** -/
theorem eq_zero_of_isEulerClass_of_section (E : GVectorBundle.{0, 0, 0} G X) {n : ℕ}
    {c : singularCohomologyB ℤ (borelSpace G X) ℤ (2 * n)} (hc : E.IsEulerClass n c)
    (s : C(X, TotalSpace ℂ E.Fiber)) (hs : ∀ (g : G) x, s (g • x) = g • s x)
    (hproj : ∀ x, (s x).proj = x) (hne : ∀ x, (s x).snd ≠ 0) : c = 0 := by
  obtain ⟨-, u, -, -, hpull⟩ := hc
  let S := BorelChart.mapSpace s hs
  have hm : Set.MapsTo S Set.univ E.borelNonzero := by
    intro y _
    induction y using Quot.ind with
    | mk p => exact ⟨(p.1, s p.2), ⟨trivial, hne p.2⟩, rfl⟩
  have hid : (BorelChart.mapSpace E.projMap E.projMap_smul).comp S = ContinuousMap.id _ := by
    ext y
    induction y using Quot.ind with
    | mk p => exact congrArg (BorelConstruction.mk p.1) (hproj p.2)
  have h := congrArg (singularCohomologyB.map ℤ ℤ (2 * n) S) hpull
  rw [singularCohomologyB.map_map, hid, singularCohomologyB.map_id,
    KhovanovB.map_forget (2 * n) S hm, forget_univ_eq_zero] at h
  exact h

/-- The trivial line bundle with the trivial action has Euler class zero. -/
theorem eq_zero_of_isEulerClass_trivial {c : singularCohomologyB ℤ (borelSpace G X) ℤ 2}
    (hc : (ofRepresentation X (1 : Representation ℂ G (Fin 1 → ℂ))
      continuous_snd).IsEulerClass 1 c) : c = 0 :=
  eq_zero_of_isEulerClass_of_section _ hc
    ⟨fun x => ⟨x, fun _ => (1 : ℂ)⟩, continuous_induced_rng.2 (continuous_id.prodMk continuous_const)⟩
    (fun _ _ => rfl) (fun _ => rfl) fun _ h => one_ne_zero (congrFun h 0)

/-- A value of rank one: on the punctured plane, where `H^*_{U(2)}` is polynomial on the Euler
class of the determinant, only the multiple `1` of that class is an Euler class.  So it is not
zero and its negative, the class of the opposite orientation, is no Euler class. -/
theorem isEulerClass_det_smul_iff
    {c : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) KhovanovB.puncturedPlane) ℤ 2}
    (hc : (KhovanovB.detBundle KhovanovB.puncturedPlane).IsEulerClass 1 c) (k : ℤ) :
    (KhovanovB.detBundle KhovanovB.puncturedPlane).IsEulerClass 1 (k • c) ↔ k = 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  obtain rfl := (KhovanovB.isEulerClass_unitaryDetRep_iff _ c).1 hc
  have h1 := (KhovanovB.isEulerClass_unitaryDetRep_iff _ _).1 h
  have h0 : (k - 1) • KhovanovB.detEuler KhovanovB.puncturedPlane = 0 := by
    rw [sub_zsmul, one_zsmul, h1, add_neg_cancel]
  have h' : Polynomial.aeval (DirectSum.of (fun n => singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) KhovanovB.puncturedPlane) ℤ n) 2
        (KhovanovB.detEuler KhovanovB.puncturedPlane))
      ((k - 1) • Polynomial.X : Polynomial ℤ) = 0 := by
    rw [map_zsmul, Polynomial.aeval_X, ← map_zsmul, h0, map_zero]
  have := congrArg (Polynomial.coeff · 1)
    (KhovanovB.bijective_aeval_detEuler.1 (h'.trans (map_zero _).symm))
  simp at this
  omega

/-- A value of sign `+1`: the Euler class of the quotient of `ℂ²` by the tautological line
restricts on every fibre `ℂP^1` to the class of a point for the complex orientation. -/
theorem isPointClass_of_isEulerClass_tautologicalQuotient
    {c : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (Projectivization ℂ (Fin 2 → ℂ))) ℤ 2}
    (hc : (tautologicalQuotient 1).IsEulerClass 1 c)
    (e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ)) :
    KhovanovB.IsPointClass (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e) c) :=
  KhovanovB.isPointClass_map_fibreInclusion hc e

open scoped LinearAlgebra.Projectivization

/-- On each fibre `ℂ²` of the bundle of the defining representation a Thom class is the product
of the classes of the two coordinate lines, in this order. -/
theorem exists_isThomClass_plane (p : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ))
    (x : ℙ ℂ (Fin 2 → ℂ)) :
    ∃ u, (ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
        (continuous_unitaryRep 2)).IsThomClass 2 u ∧
      relativeCohomology.map ℤ ℤ 4
        ((ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
          (continuous_unitaryRep 2)).fibreFrame p x (LinearEquiv.refl ℂ (Fin 2 → ℂ)))
        ((ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
          (continuous_unitaryRep 2)).mapsTo_fibreFrame p x (LinearEquiv.refl ℂ (Fin 2 → ℂ))) u =
        relativeCohomology.map ℤ ℤ 4 OpenCochains.twoCoord OpenCochains.mapsTo_twoCoord
          (OpenCochains.quadClass ℤ) := by
  obtain ⟨-, u, hu, -, -⟩ :=
    (BorelChart.isEulerClass_unitaryRep_iff (X := ℙ ℂ (Fin 2 → ℂ)) _).2 rfl
  exact ⟨u, hu, (hu p x _).trans OpenCochains.complexGenerator_two⟩

/-- A value of rank two: over `ℂP^1` the Euler class of `ℂ²` is the product of those of the
tautological line, `d - q`, and of the quotient line, `q`. -/
theorem eq_cup_of_isEulerClass_plane
    {c : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 4}
    (hc : (ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
      (continuous_unitaryRep 2)).IsEulerClass 2 c)
    {d q : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hd : (KhovanovB.detBundle (ℙ ℂ (Fin 2 → ℂ))).IsEulerClass 1 d)
    (hq : (tautologicalQuotient 1).IsEulerClass 1 q) :
    c = cupProductB (LinearMap.mul ℤ ℤ) (d - q) q := by
  obtain rfl := (BorelChart.isEulerClass_unitaryRep_iff _).1 hc
  obtain rfl := (KhovanovB.isEulerClass_unitaryDetRep_iff _ d).1 hd
  obtain rfl := (KhovanovB.isQuotientChernClass_iff q).1 hq
  rw [← KhovanovB.map_borelProjection_chernTwo,
    KhovanovB.map_borelProjection_chernTwo_eq_cup, KhovanovB.map_borelProjection_chernOne]

/-- The Euler class of rank two over `ℂP^1` exists, so the formula is not vacuous. -/
theorem exists_isEulerClass_plane :
    ∃ c, (ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
      (continuous_unitaryRep 2)).IsEulerClass 2 c :=
  ⟨_, (BorelChart.isEulerClass_unitaryRep_iff _).2 rfl⟩

/-- Only the multiple one is an Euler class. -/
theorem isEulerClass_plane_smul_iff
    {c : singularCohomologyB ℤ
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 4}
    (hc : (ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
      (continuous_unitaryRep 2)).IsEulerClass 2 c) (k : ℤ) :
    (ofRepresentation (ℙ ℂ (Fin 2 → ℂ)) (unitaryRep 2)
      (continuous_unitaryRep 2)).IsEulerClass 2 (k • c) ↔ k = 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  obtain rfl := (BorelChart.isEulerClass_unitaryRep_iff _).1 hc
  have h1 := (BorelChart.isEulerClass_unitaryRep_iff _).1 h
  rw [← KhovanovB.map_borelProjection_chernTwo,
    KhovanovB.map_borelProjection_chernTwo_eq_cup] at h1
  set d := singularCohomologyB.map ℤ ℤ 2 (KhovanovB.borelProjection (ℙ ℂ (Fin 2 → ℂ))) KhovanovB.chernOne with hd
  set q := KhovanovB.quotientEuler
  have h0 : MvPolynomial.C (k - 1) * ((MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 1) =
      (0 : MvPolynomial (Fin 2) ℤ) := KhovanovB.bijective_evenEval_projectiveLine.1 (by
    rw [MvPolynomial.C_mul', map_zero, map_smul, map_mul, map_sub,
      evenEval_X, evenEval_X]
    change (k - 1) • ((DirectSum.of _ 2 d - DirectSum.of _ 2 q) * DirectSum.of _ 2 q) = 0
    rw [← map_sub, DirectSum.of_mul_of, ← map_zsmul]
    refine (congrArg _ ?_).trans (map_zero _)
    rw [sub_zsmul, one_zsmul]
    exact add_neg_eq_zero.2 h1)
  rcases mul_eq_zero.1 h0 with h | h
  · rwa [MvPolynomial.C_eq_zero, sub_eq_zero] at h
  · have := congrArg (MvPolynomial.eval ![2, 1]) h
    simp at this

end Topology.GVectorBundle
