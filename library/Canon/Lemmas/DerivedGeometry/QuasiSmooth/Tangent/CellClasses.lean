import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.CellComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Kaehler
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Transport

/-!
# Families on a derived fibre and their coordinates

Let cells bound cycles `z j` of degree zero of `U` and let `h : E → A` be a quasi-isomorphism that
is zero on the cells.  When the linear complex of `U` is exact in degree one and `Ω` of `H₀(U)` is
projective, the pullback to `U` of a family on the generators of degree one of `A` that kills the
linear differential is the negative of some `ψ` after the linear differential; the values of `ψ`
on the `z j` are *coordinates* of the family.  Every vector occurs, and a family is trivial
exactly when its coordinates are the values on the classes of the `z j` of a derivation.

* `DerivedGeometry.CellExtension.exists_coordinates`: existence of coordinates;
* `DerivedGeometry.CellExtension.exists_family_of_coordinates`: every vector occurs;
* `DerivedGeometry.CellExtension.exists_derivation_of_trivial`, `trivial_of_derivation`: the
  relations.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open PathForms Amplitude

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A U : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GU : FreeGenerators U)

omit [Algebra ℚ k] in
theorem evalValues_single_one (f : U ⟶ A) (φ : GU.Index → A.zeroHomology) (i : GU.Index) :
    evalValues GU f φ (Finsupp.single i 1) = φ i := by
  rw [evalValues_single, map_one, one_mul]

/-- The differential of a chain of degree one lives in degree zero. -/
theorem linearD_apply_eq_zero_of_mem {x : GU.LinearModule} (hx : x ∈ GU.linearPiece 1)
    {j : GU.Index} (hj : GU.degree j ≠ 0) : GU.linearD x j = 0 := by
  rw [← x.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi : GU.degree i = 1 := by_contra fun h =>
    Finsupp.mem_support_iff.1 hi ((GU.mem_linearPiece).1 hx i h)
  rw [GU.linearD_single, Finsupp.smul_apply,
    GU.linearPart_apply_eq_zero (U.obj.d_mem (GU.gen_mem i)) (by omega), smul_zero]

variable [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]]

/-- With projective differentials and a linear complex exact in degree one, a family on the
generators of degree one that kills the linear differential factors through it. -/
theorem exists_evalValues_eq_of_projective (f : U ⟶ A)
    (h₁ : ∀ z : GU.LinearModule, (∀ i, GU.degree i ≠ 1 → z i = 0) → GU.linearD z = 0 →
      ∃ w : GU.LinearModule, (∀ i, GU.degree i ≠ 2 → w i = 0) ∧ GU.linearD w = z)
    (φ : GU.Index → A.zeroHomology) (hφ : ∀ z, evalValues GU f φ (GU.linearD z) = 0) :
    ∃ ψ : GU.Index → A.zeroHomology, ∀ x ∈ GU.linearPiece 1,
      evalValues GU f φ x = evalValues GU f ψ (GU.linearD x) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_lifting_property GU.kaehlerMap LinearMap.id
    GU.surjective_kaehlerMap
  let res : GU.LinearModule →ₗ[U.zeroHomology] GU.LinearModule :=
    (GU.linearPiece 0).subtype.comp
      (Finsupp.restrictDom U.zeroHomology U.zeroHomology {i | GU.degree i = 0})
  let r : GU.LinearModule →ₗ[U.zeroHomology] GU.LinearModule :=
    res ∘ₗ (LinearMap.id - s ∘ₗ GU.kaehlerMap)
  have hκres : ∀ z, GU.kaehlerMap (res z) = GU.kaehlerMap z := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single i c =>
      by_cases hi : GU.degree i = 0
      · rw [show res (Finsupp.single i c) = Finsupp.single i c from
          Finsupp.filter_single_of_pos (fun i => GU.degree i = 0) hi]
      · rw [show res (Finsupp.single i c) = 0 from
          Finsupp.filter_single_of_neg (fun i => GU.degree i = 0) hi, map_zero,
          FreeGenerators.kaehlerMap, Finsupp.linearCombination_single,
          GU.classZero_of_ne (by exact_mod_cast hi) (GU.gen_mem i), Derivation.map_zero, smul_zero]
  have hκr : ∀ z, GU.kaehlerMap (r z) = 0 := fun z => by
    rw [LinearMap.comp_apply, hκres, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]
  have hr0 : ∀ z i, GU.degree i ≠ 0 → r z i = 0 := fun z i hi => Finsupp.filter_apply_neg _ _ hi
  have hlift : ∀ j, ∃ w : GU.LinearModule, (∀ i, GU.degree i ≠ 1 → w i = 0) ∧
      GU.linearD w = r (Finsupp.single j 1) := fun j => by
    obtain ⟨w, hw, hdw⟩ := GU.exists_linearDWith_eq_of_kaehler U.zeroHomology
      (r (Finsupp.single j 1)) (fun i hi => hr0 _ i hi) (by
        have h := congrArg (fun e => (1 : U.zeroHomology) ⊗ₜ[U.zeroHomology] e)
          (hκr (Finsupp.single j 1))
        rw [TensorProduct.tmul_zero, FreeGenerators.kaehlerMap, Finsupp.linearCombination_apply,
          Finsupp.sum, TensorProduct.tmul_sum] at h
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
        rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one])
    exact ⟨w, hw, (LinearMap.congr_fun GU.linearDWith_self w).symm.trans hdw⟩
  choose w hw hdw using hlift
  let W : GU.LinearModule →ₗ[U.zeroHomology] GU.LinearModule :=
    Finsupp.linearCombination U.zeroHomology w
  refine ⟨fun j => evalValues GU f φ (w j), fun x hx => ?_⟩
  have hW : ∀ y, evalValues GU f (fun j => evalValues GU f φ (w j)) y = evalValues GU f φ (W y) :=
    fun y => by
      induction y using Finsupp.induction_linear with
      | zero => rw [LinearMap.map_zero, map_zero, LinearMap.map_zero]
      | add p q hp hq => rw [LinearMap.map_add, map_add, LinearMap.map_add, hp, hq]
      | single j c =>
        rw [evalValues_single, Finsupp.linearCombination_single, LinearMap.map_smulₛₗ, smul_eq_mul]
        rfl
  have hdW : GU.linearD (W (GU.linearD x)) = GU.linearD x := by
    have e : GU.linearD ∘ₗ W = r := Finsupp.lhom_ext fun j c => by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, hdw, ← map_smul,
        Finsupp.smul_single_one]
    refine (LinearMap.congr_fun e _).trans ?_
    show res (GU.linearD x - s (GU.kaehlerMap (GU.linearD x))) = _
    rw [GU.kaehlerMap_linearD, map_zero, sub_zero]
    exact Finsupp.ext fun j => by
      by_cases hj : GU.degree j = 0
      · exact Finsupp.filter_apply_pos (fun i => GU.degree i = 0) _ hj
      · rw [linearD_apply_eq_zero_of_mem GU hx hj]
        exact Finsupp.filter_apply_neg (fun i => GU.degree i = 0) _ hj
  obtain ⟨η, -, hη⟩ := h₁ (x - W (GU.linearD x))
    (fun j hj => by
      rw [Finsupp.sub_apply, (GU.mem_linearPiece).1 hx j hj, zero_sub, neg_eq_zero,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [Finsupp.smul_apply, hw l j hj, smul_zero])
    (by rw [map_sub, hdW, sub_self])
  have e := congrArg (evalValues GU f φ) hη
  rw [hφ, LinearMap.map_sub, eq_comm, sub_eq_zero, ← hW] at e
  exact e

/-- A family killing the linear differential from degree one comes from a derivation. -/
theorem exists_derivation_of_evalValues_linearD (f : U ⟶ A)
    (hf : Function.Surjective (mapZeroHomology f)) (ψ : GU.Index → A.zeroHomology)
    (hψ : ∀ x ∈ GU.linearPiece 1, evalValues GU f ψ (GU.linearD x) = 0) :
    ∃ D : Derivation k U.zeroHomology U.zeroHomology, ∀ a ∈ U.obj.deg 0,
      evalValues GU f ψ (GU.linearPart a) = mapZeroHomology f (D (GU.classZero a)) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_lifting_property GU.kaehlerMap LinearMap.id
    GU.surjective_kaehlerMap
  -- the family in degree zero
  let ψ₀ : GU.Index → A.zeroHomology := fun j => if GU.degree j = 0 then ψ j else 0
  choose b hb using fun j => hf (ψ₀ j)
  let Φ : GU.LinearModule →ₗ[U.zeroHomology] U.zeroHomology :=
    Finsupp.linearCombination U.zeroHomology b
  have hΦ : ∀ z, mapZeroHomology f (Φ z) = evalValues GU f ψ₀ z := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, LinearMap.map_zero]
    | add p q hp hq => rw [map_add, map_add, LinearMap.map_add, hp, hq]
    | single j c =>
      rw [Finsupp.linearCombination_single, smul_eq_mul, map_mul, evalValues_single, hb]
  have hψ₀ : ∀ z, evalValues GU f ψ₀ (GU.linearD z) = 0 := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero, LinearMap.map_zero]
    | add p q hp hq => rw [map_add, LinearMap.map_add, hp, hq, add_zero]
    | single i c =>
      rw [GU.linearD_single, LinearMap.map_smulₛₗ]
      by_cases hi : GU.degree i = 1
      · have hlin : GU.linearPart (U.obj.d (GU.gen i)) = GU.linearD (Finsupp.single i 1) := by
          rw [GU.linearD_single, one_smul]
        have h := hψ _ ((GU.mem_linearPiece).2 fun j hj =>
          Finsupp.single_eq_of_ne (a := i) (b := (1 : U.zeroHomology))
            (by rintro rfl; exact hj hi))
        rw [← hlin] at h
        rw [evalValues_congr GU f (φ' := ψ) fun j hj => if_pos (by_contra fun hne =>
          hj (GU.linearPart_apply_eq_zero (U.obj.d_mem (GU.gen_mem i)) (by omega))), h, smul_zero]
      · have hzero : ∀ j, GU.linearPart (U.obj.d (GU.gen i)) j ≠ 0 → ψ₀ j = 0 := fun j hj =>
          if_neg fun h0 =>
            hj (GU.linearPart_apply_eq_zero (U.obj.d_mem (GU.gen_mem i)) (by omega))
        rw [evalValues_congr GU f (φ' := 0) hzero, evalValues_zero, smul_zero]
  have hker : ∀ z, GU.kaehlerMap z = 0 → evalValues GU f ψ₀ z = 0 := fun z hz => by
    obtain ⟨⟨a, p⟩, rfl⟩ := (GU.exact_kaehlerRelations z).1 hz
    rw [FreeGenerators.kaehlerRelations, LinearMap.coprod_apply, LinearMap.map_add, hψ₀, zero_add]
    refine (evalValues_congr GU f (φ' := 0) fun j hj => if_neg fun h0 => ?_).trans
      (evalValues_zero GU f _)
    exact hj ((Finsupp.mem_supported' _ _).1 p.2 j fun h => h h0)
  refine ⟨(Φ ∘ₗ s).compDer (KaehlerDifferential.D k U.zeroHomology), fun a ha => ?_⟩
  show _ = mapZeroHomology f (Φ (s (KaehlerDifferential.D k U.zeroHomology (GU.classZero a))))
  rw [← GU.kaehlerMap_linearPart, hΦ, ← sub_eq_zero]
  refine Eq.trans ?_ (hker (GU.linearPart a - s (GU.kaehlerMap (GU.linearPart a))) (by
    rw [map_sub, ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]))
  rw [LinearMap.map_sub]
  refine congrArg (· - _) (evalValues_congr GU f fun j hj => (if_pos ?_).symm)
  exact by_contra fun hne => hj (GU.linearPart_apply_eq_zero ha (by exact_mod_cast hne))

omit [Algebra ℚ k] [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]] in
/-- The family of a derivation on the differentials of the classes of generators. -/
theorem evalValues_derivation (f : U ⟶ A) (D : Derivation k U.zeroHomology U.zeroHomology)
    (z : GU.LinearModule) :
    evalValues GU f (fun j => mapZeroHomology f (D (GU.classZero (GU.gen j)))) z =
      mapZeroHomology f (D.liftKaehlerDifferential (GU.kaehlerMap z)) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, map_zero, map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, map_add, map_add, map_add, hp, hq]
  | single j c =>
    rw [evalValues_single, FreeGenerators.kaehlerMap, Finsupp.linearCombination_single, map_smul,
      Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]

namespace CellExtension

variable (E : CellExtension U) (hdeg : ∀ j, E.degree j = 1) {z : E.Index → U.zeroCycles}
  (hz : ∀ j, E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom (z j).1)
  (h : E.total ⟶ A) (hgen : ∀ j, h.hom.toAlgHom (E.gen j) = 0)

omit [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]] in
/-- The values of a family on the generators of the extension at an element of the base. -/
theorem evalValues_linearPart_incl (φ : (E.generators GU).Index → A.zeroHomology)
    (r : U.obj.carrier) :
    evalValues (E.generators GU) h φ ((E.generators GU).linearPart (E.incl.hom.toAlgHom r)) =
      evalValues GU (E.incl ≫ h) (fun i => φ (E.baseIndex GU i)) (GU.linearPart r) := by
  rw [linearPart_map (E.generators GU) GU E.incl, evalValues_linearComplexMap]
  refine evalValues_congr GU _ fun i _ => ?_
  show evalValues (E.generators GU) h φ
    ((E.generators GU).linearPart (E.incl.hom.toAlgHom (GU.gen i))) = _
  rw [← E.gen_baseIndex GU i, FreeGenerators.linearPart_gen, evalValues_single_one]

variable (h₁ : ∀ w : GU.LinearModule, (∀ i, GU.degree i ≠ 1 → w i = 0) → GU.linearD w = 0 →
    ∃ v : GU.LinearModule, (∀ i, GU.degree i ≠ 2 → v i = 0) ∧ GU.linearD v = w)

include h₁ in
/-- **Coordinates exist.** The pullback to the base of a family killing the linear differential
is trivial. -/
theorem exists_coordinates (χ : GA.Index → A.zeroHomology)
    (hχ : ∀ y, evalValues GA (𝟙 A) χ (GA.linearD y) = 0) :
    ∃ ψ : GU.Index → A.zeroHomology, ∀ x ∈ GU.linearPiece 1,
      evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
        -evalValues GU (E.incl ≫ h) ψ (GU.linearD x) := by
  have hpull : ∀ x, evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
      evalValues GU (E.incl ≫ h) (fun i =>
        evalValues GA (𝟙 A) χ (GA.linearPart ((E.incl ≫ h).hom.toAlgHom (GU.gen i)))) x :=
    fun x => by
    rw [evalValues_linearComplexMap, Category.comp_id]
  obtain ⟨ψ, hψ⟩ := exists_evalValues_eq_of_projective GU (E.incl ≫ h) h₁ _ fun y => by
    rw [← hpull, linearComplexMap_linearD, hχ]
  exact ⟨-ψ, fun x hx => by rw [evalValues_neg, neg_neg, hpull, hψ x hx]⟩

variable (hinj : ∀ (m : ℤ), ∀ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
    h.hom.toAlgHom b = A.obj.d a → ∃ c ∈ E.total.obj.deg (m + 1), E.total.obj.d c = b)
  (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
    ∃ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
      a = h.hom.toAlgHom b + A.obj.d c)

omit [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]] in
include hdeg hz hgen hinj hsurj GU in
/-- **Every vector is one of coordinates.** -/
theorem exists_family_of_coordinates (ξ : E.Index → A.zeroHomology) :
    ∃ χ : GA.Index → A.zeroHomology, (∀ i, GA.degree i ≠ 1 → χ i = 0) ∧
      (∀ y, evalValues GA (𝟙 A) χ (GA.linearD y) = 0) ∧
      ∃ ψ : GU.Index → A.zeroHomology,
        (∀ x ∈ GU.linearPiece 1, evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
          -evalValues GU (E.incl ≫ h) ψ (GU.linearD x)) ∧
        ∀ j, evalValues GU (E.incl ≫ h) ψ (GU.linearPart (z j).1) = ξ j := by
  classical
  let GE := E.generators GU
  let φ : GE.Index → A.zeroHomology := fun l =>
    if hl : ∃ j, l = E.cellIndex GU j then ξ hl.choose else 0
  have hcell : ∀ j, φ (E.cellIndex GU j) = ξ j := fun j => by
    have hl : ∃ j', E.cellIndex GU j = E.cellIndex GU j' := ⟨j, rfl⟩
    show dite _ _ _ = ξ j
    rw [dif_pos hl, ← (E.cellIndex_inj GU).1 hl.choose_spec]
  have hbase : ∀ i, φ (E.baseIndex GU i) = 0 := fun i =>
    dif_neg fun ⟨j, e⟩ => E.baseIndex_ne_cellIndex GU i j e
  have hφ₁ : ∀ l, GE.degree l ≠ 1 → φ l = 0 := fun l hl => by
    rcases E.generators_cases GU l with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hbase i
    · exact absurd ((E.degree_cellIndex GU j).trans (hdeg j)) hl
  have hφ₂ : ∀ y, evalValues GE h φ (GE.linearD y) = 0 :=
    evalValues_linearD_eq_zero_of_gen GE hφ₁ fun l hl => by
      rcases E.generators_cases GU l with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [E.gen_baseIndex, ← E.incl.hom.map_d, E.evalValues_linearPart_incl GU h,
          funext hbase]
        exact evalValues_zero GU _ _
      · rw [E.degree_cellIndex, hdeg] at hl
        omega
  obtain ⟨χ, hχ₁, hχ₂, ψ, hψ⟩ := exists_values_of_quasiIso GA GE h hinj hsurj φ hφ₁ hφ₂
  refine ⟨χ, hχ₁, hχ₂, fun i => -ψ (E.baseIndex GU i), fun x hx => ?_, fun j => ?_⟩
  · have hlift : linearComplexMap GE GU E.incl x ∈ GE.linearPiece 1 :=
      linearComplexMap_mem_linearPiece GE GU hx
    have e := hψ _ hlift
    have hcomp : evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
        evalValues GA (𝟙 A) χ (linearComplexMap GA GE h (linearComplexMap GE GU E.incl x)) := by
      rw [evalValues_linearComplexMap, evalValues_linearComplexMap, evalValues_linearComplexMap,
        Category.comp_id, Category.comp_id]
      refine evalValues_congr GU _ fun i _ => ?_
      rw [← E.gen_baseIndex GU i, FreeGenerators.linearPart_gen, evalValues_single_one,
        E.gen_baseIndex]
      rfl
    rw [← hcomp, evalValues_linearComplexMap GU GE E.incl h,
      show evalValues GU (E.incl ≫ h) (fun i => evalValues GE h φ
          (GE.linearPart (E.incl.hom.toAlgHom (GU.gen i)))) x = 0 from
        (evalValues_congr GU _ (φ' := 0) fun i _ => by
          rw [← E.gen_baseIndex GU i, FreeGenerators.linearPart_gen, evalValues_single_one,
            hbase, Pi.zero_apply]).trans (evalValues_zero GU _ _),
      zero_add, ← linearComplexMap_linearD, evalValues_linearComplexMap GU GE E.incl h ψ] at e
    rw [show (fun i => -ψ (E.baseIndex GU i)) = -fun i => ψ (E.baseIndex GU i) from rfl,
      evalValues_neg, neg_neg, e]
    refine evalValues_congr GU _ fun i _ => ?_
    rw [← E.gen_baseIndex GU i, FreeGenerators.linearPart_gen, evalValues_single_one]
  · have hmem : Finsupp.single (E.cellIndex GU j) (1 : E.total.zeroHomology) ∈ GE.linearPiece 1 :=
      (GE.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne (by
        rintro rfl; exact hl ((E.degree_cellIndex GU j).trans (hdeg j)))
    have e := hψ _ hmem
    rw [linearComplexMap_single, map_one, one_smul, E.gen_cellIndex, hgen, map_zero,
      LinearMap.map_zero, evalValues_single_one, hcell, GE.linearD_single, one_smul,
      E.gen_cellIndex, hz, E.evalValues_linearPart_incl GU h] at e
    rw [show (fun i => -ψ (E.baseIndex GU i)) = -fun i => ψ (E.baseIndex GU i) from rfl,
      evalValues_neg]
    exact neg_eq_of_add_eq_zero_left e.symm

omit [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]] in
include hz hgen hinj hsurj GU in
/-- **Derivations give trivial families.** A family with coordinates the values of a derivation
is trivial. -/
theorem trivial_of_derivation (χ : GA.Index → A.zeroHomology)
    (hχ : ∀ y, evalValues GA (𝟙 A) χ (GA.linearD y) = 0) (ψ : GU.Index → A.zeroHomology)
    (hψ : ∀ x ∈ GU.linearPiece 1, evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
      -evalValues GU (E.incl ≫ h) ψ (GU.linearD x))
    (D : Derivation k U.zeroHomology U.zeroHomology)
    (hD : ∀ j, evalValues GU (E.incl ≫ h) ψ (GU.linearPart (z j).1) =
      mapZeroHomology (E.incl ≫ h) (D (GU.classZero (z j).1))) :
    ∃ ω : GA.Index → A.zeroHomology, ∀ y ∈ GA.linearPiece 1,
      evalValues GA (𝟙 A) χ y = evalValues GA (𝟙 A) ω (GA.linearD y) := by
  classical
  let GE := E.generators GU
  obtain ⟨g, H, h₀, h₁', -⟩ := exists_quasiInverse GA hinj hsurj
  let χD : GU.Index → A.zeroHomology := fun i =>
    mapZeroHomology (E.incl ≫ h) (D (GU.classZero (GU.gen i)))
  let ω₀ : GE.Index → A.zeroHomology := fun l =>
    if hl : ∃ i, l = E.baseIndex GU i then -ψ hl.choose + χD hl.choose else 0
  have hω₀ : (fun i => ω₀ (E.baseIndex GU i)) = -ψ + χD := funext fun i => by
    have hl : ∃ i', E.baseIndex GU i = E.baseIndex GU i' := ⟨i, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hl, ← (E.baseIndex_inj GU).1 hl.choose_spec]
    rfl
  refine exists_evalValues_linearD_of_retraction GA GE h₀ h₁' (𝟙 A) χ hχ ω₀ fun x hx => ?_
  rw [Category.comp_id, ← x.sum_single, map_finsuppSum, map_finsuppSum, map_finsuppSum,
    map_finsuppSum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : GE.degree l = 1 := by_contra fun hne =>
    Finsupp.mem_support_iff.1 hl ((GE.mem_linearPiece).1 hx l hne)
  show evalValues GA (𝟙 A) χ (linearComplexMap GA GE h (Finsupp.single l (x l))) =
    evalValues GE h ω₀ (GE.linearD (Finsupp.single l (x l)))
  rw [linearComplexMap_single, LinearMap.map_smulₛₗ, GE.linearD_single, LinearMap.map_smulₛₗ]
  refine congr_arg₂ (· • ·) (mapZeroHomology_id_apply _) ?_
  rcases E.generators_cases GU l with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [E.gen_baseIndex, ← E.incl.hom.map_d, E.evalValues_linearPart_incl GU h, hω₀,
      evalValues_add, evalValues_neg, evalValues_derivation, GU.kaehlerMap_linearPart,
      GU.classZero_d, Derivation.map_zero, map_zero, map_zero, add_zero]
    have hi : Finsupp.single i (1 : U.zeroHomology) ∈ GU.linearPiece 1 :=
      (GU.mem_linearPiece).2 fun l' hl' => Finsupp.single_eq_of_ne (by
        rintro rfl; exact hl' hl)
    have e := hψ _ hi
    rw [linearComplexMap_single, map_one, one_smul, GU.linearD_single, one_smul] at e
    exact e
  · rw [E.gen_cellIndex, hgen, map_zero, LinearMap.map_zero, hz,
      E.evalValues_linearPart_incl GU h, hω₀, evalValues_add, evalValues_neg,
      evalValues_derivation, GU.kaehlerMap_linearPart, Derivation.liftKaehlerDifferential_comp_D,
      ← hD, neg_add_cancel]

include hz hgen in
/-- **Trivial families have the values of derivations as coordinates.** -/
theorem exists_derivation_of_trivial (hsurj₀ : Function.Surjective (mapZeroHomology (E.incl ≫ h)))
    (χ ω : GA.Index → A.zeroHomology)
    (hω : ∀ y ∈ GA.linearPiece 1,
      evalValues GA (𝟙 A) χ y = evalValues GA (𝟙 A) ω (GA.linearD y))
    (ψ : GU.Index → A.zeroHomology)
    (hψ : ∀ x ∈ GU.linearPiece 1, evalValues GA (𝟙 A) χ (linearComplexMap GA GU (E.incl ≫ h) x) =
      -evalValues GU (E.incl ≫ h) ψ (GU.linearD x)) :
    ∃ D : Derivation k U.zeroHomology U.zeroHomology, ∀ j,
      evalValues GU (E.incl ≫ h) ψ (GU.linearPart (z j).1) =
        mapZeroHomology (E.incl ≫ h) (D (GU.classZero (z j).1)) := by
  let ω' : GU.Index → A.zeroHomology := fun i =>
    evalValues GA (𝟙 A) ω (GA.linearPart ((E.incl ≫ h).hom.toAlgHom (GU.gen i)))
  have hω' : ∀ x, evalValues GA (𝟙 A) ω (linearComplexMap GA GU (E.incl ≫ h) x) =
      evalValues GU (E.incl ≫ h) ω' x := fun x => by
    rw [evalValues_linearComplexMap, Category.comp_id]
  obtain ⟨D, hD⟩ := exists_derivation_of_evalValues_linearD GU (E.incl ≫ h) hsurj₀ (ψ + ω')
    fun x hx => by
      rw [evalValues_add, ← hω', linearComplexMap_linearD,
        ← hω _ (linearComplexMap_mem_linearPiece GA GU hx), hψ x hx, add_neg_cancel]
  refine ⟨D, fun j => ?_⟩
  rw [← hD _ (z j).2.1, evalValues_add, ← hω', ← linearPart_map GA GU,
    show (E.incl ≫ h).hom.toAlgHom (z j).1 = 0 from by
      show h.hom.toAlgHom (E.incl.hom.toAlgHom (z j).1) = 0
      rw [← hz, h.hom.map_d, hgen, map_zero],
    map_zero, LinearMap.map_zero, add_zero]

end CellExtension

end DerivedGeometry
